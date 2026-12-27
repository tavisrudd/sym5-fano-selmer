//! Owned FLINT rational and Arb polynomials. Constants have degree at most zero.
mod raw {
    #![allow(warnings)]
    include!(concat!(env!("OUT_DIR"), "/ffi.rs"));
    // FLINT exports these inline functions, omitted by bindgen.
    extern "C" {
        pub fn arb_init(x: *mut arb_struct);
        pub fn fmpq_init(x: *mut fmpq);
        pub fn fmpq_clear(x: *mut fmpq);
        pub fn arb_poly_scalar_div(
            z: *mut arb_poly_struct,
            x: *const arb_poly_struct,
            c: *const arb_struct,
            prec: slong,
        );
        pub fn arb_poly_truncate(z: *mut arb_poly_struct, n: slong);
    }
}
use raw::*;
use std::{ffi::CString, mem::MaybeUninit, ops::*};
const PREC: i64 = 768;
macro_rules! owned {
    ($name:ident,$raw:ident,$init:ident,$clear:ident) => {
        pub struct $name($raw);
        impl $name {
            fn new() -> Self {
                let mut p = MaybeUninit::uninit();
                // Each initializer constructs a zero. No raw value escapes.
                unsafe {
                    $init(p.as_mut_ptr());
                    Self(p.assume_init())
                }
            }
        }
        impl Drop for $name {
            fn drop(&mut self) {
                unsafe { $clear(&mut self.0) }
            }
        }
    };
}
owned!(A, arb_poly_struct, arb_poly_init, arb_poly_clear);
owned!(Q, fmpq_poly_struct, fmpq_poly_init, fmpq_poly_clear);
owned!(Ball, arb_struct, arb_init, arb_clear);
owned!(Rat, fmpq, fmpq_init, fmpq_clear);
macro_rules! op {
    ($ty:ident,$tr:ident,$fun:ident,$ffi:ident $(,$prec:expr)?)=>{
        impl $tr<&$ty> for &$ty {type Output=$ty;fn $fun(self,b:&$ty)->$ty{
            let mut r=$ty::new();
            unsafe{$ffi(&mut r.0,&self.0,&b.0 $(,$prec)?)};
            r
        }}
        more!($ty,$tr,$fun);
    }
}
macro_rules! more {
    ($ty:ident,$tr:ident,$fun:ident) => {
        impl $tr<$ty> for &$ty {
            type Output = $ty;
            fn $fun(self, b: $ty) -> $ty {
                self.$fun(&b)
            }
        }
        impl $tr<&$ty> for $ty {
            type Output = $ty;
            fn $fun(self, b: &$ty) -> $ty {
                (&self).$fun(b)
            }
        }
        impl $tr<$ty> for $ty {
            type Output = $ty;
            fn $fun(self, b: $ty) -> $ty {
                (&self).$fun(&b)
            }
        }
        impl $tr<i64> for &$ty {
            type Output = $ty;
            fn $fun(self, b: i64) -> $ty {
                self.$fun(&$ty::from(b))
            }
        }
        impl $tr<i64> for $ty {
            type Output = $ty;
            fn $fun(self, b: i64) -> $ty {
                (&self).$fun(b)
            }
        }
    };
}
macro_rules! poly{
    ($ty:ident,$set:ident,$set_si:ident,$coeff:ident,$get:ident,$pow:ident,$compose:ident,$scalar:ident,$div:ident $(,$prec:expr)?)=>{
        impl Clone for $ty {fn clone(&self)->Self{let mut r=Self::new();unsafe{$set(&mut r.0,&self.0)};r}}
        impl From<i64> for $ty {fn from(v:i64)->Self{let mut r=Self::new();unsafe{$set_si(&mut r.0,v)};r}}
        impl $ty {
            pub fn deg(&self)->i64{self.0.length-1}
            pub fn x()->Self{let mut r=Self::new();unsafe{$coeff(&mut r.0,1,1)};r}
            fn get(&self,i:i64)->$scalar{assert!(i>=0);let mut c=$scalar::new();unsafe{$get(&mut c.0,&self.0,i)};c}
            fn constant(&self)->$scalar{assert!(self.deg()<=0);self.get(0)}
            pub fn pow(&self,n:i64)->Self{assert!(n>=0);let mut r=Self::new();unsafe{$pow(&mut r.0,&self.0,n as u64 $(,$prec)?)};r}
            pub fn at(&self,v:&Self)->Self{let mut r=Self::new();unsafe{$compose(&mut r.0,&self.0,&v.0 $(,$prec)?)};r}
        }
        impl Div<&$ty> for &$ty {type Output=$ty;fn div(self,d:&$ty)->$ty{
            assert_eq!(d.deg(),0);
            let mut r=$ty::new();unsafe{$div(&mut r.0,&self.0,&d.constant().0 $(,$prec)?)};r
        }}
        more!($ty,Div,div);
        impl std::iter::Sum for $ty {fn sum<I:Iterator<Item=Self>>(it:I)->Self{it.fold(Self::new(),|a,b|a+b)}}
    }
}
poly!(
    Q,
    fmpq_poly_set,
    fmpq_poly_set_si,
    fmpq_poly_set_coeff_si,
    fmpq_poly_get_coeff_fmpq,
    fmpq_poly_pow,
    fmpq_poly_compose,
    Rat,
    fmpq_poly_scalar_div_fmpq
);
poly!(
    A,
    arb_poly_set,
    arb_poly_set_si,
    arb_poly_set_coeff_si,
    arb_poly_get_coeff_arb,
    arb_poly_pow_ui,
    arb_poly_compose,
    Ball,
    arb_poly_scalar_div,
    PREC
);
op!(A, Add, add, arb_poly_add, PREC);
op!(A, Sub, sub, arb_poly_sub, PREC);
op!(A, Mul, mul, arb_poly_mul, PREC);
op!(Q, Add, add, fmpq_poly_add);
op!(Q, Sub, sub, fmpq_poly_sub);
op!(Q, Mul, mul, fmpq_poly_mul);
impl Q {
    pub fn coeff(&self, i: i64) -> Self {
        let mut r = Self::new();
        unsafe { fmpq_poly_set_fmpq(&mut r.0, &self.get(i).0) };
        r
    }
    pub fn ball(&self) -> A {
        let mut r = A::new();
        unsafe { arb_poly_set_fmpq_poly(&mut r.0, &self.0, PREC) };
        r
    }
    pub fn strip(&self) -> Self {
        let i = (0..=self.deg())
            .find(|&j| self.coeff(j).deg() == 0)
            .expect("zero polynomial");
        let mut r = Self::new();
        unsafe { fmpq_poly_shift_right(&mut r.0, &self.0, i) };
        r
    }
}
macro_rules! unary {
    ($name:ident,$f:ident) => {
        pub fn $name(&self) -> Self {
            let mut r = Ball::new();
            unsafe { $f(&mut r.0, &self.constant().0, PREC) };
            Self::scalar(r)
        }
    };
}
impl A {
    fn scalar(b: Ball) -> Self {
        let mut v = Self::new();
        unsafe { arb_poly_set_coeff_arb(&mut v.0, 0, &b.0) };
        v
    }
    pub fn decimal(s: &str) -> Self {
        let mut b = Ball::new();
        unsafe {
            assert_eq!(
                arb_set_str(&mut b.0, CString::new(s).unwrap().as_ptr(), PREC),
                0
            )
        };
        Self::scalar(b)
    }
    pub fn pi() -> Self {
        let mut b = Ball::new();
        unsafe { arb_const_pi(&mut b.0, PREC) };
        Self::scalar(b)
    }
    pub fn euler() -> Self {
        let mut b = Ball::new();
        unsafe { arb_const_euler(&mut b.0, PREC) };
        Self::scalar(b)
    }
    pub fn positive(&self) -> bool {
        unsafe { arb_is_positive(&self.constant().0) != 0 }
    }
    pub fn gt(&self, d: &Self) -> bool {
        unsafe { arb_gt(&self.constant().0, &d.constant().0) != 0 }
    }
    pub fn lt(&self, d: &Self) -> bool {
        d.gt(self)
    }
    pub fn hull(&self, d: &Self) -> Self {
        let mut b = Ball::new();
        unsafe { arb_union(&mut b.0, &self.constant().0, &d.constant().0, PREC) };
        Self::scalar(b)
    }
    pub fn coeff(&self, i: i64) -> Self {
        Self::scalar(self.get(i))
    }
    pub fn set(&mut self, i: i64, v: &A) {
        assert!(i >= 0);
        unsafe { arb_poly_set_coeff_arb(&mut self.0, i, &v.constant().0) }
    }
    pub fn trunc(mut self, n: i64) -> Self {
        assert!(n >= 0);
        unsafe { arb_poly_truncate(&mut self.0, n) };
        self
    }
    pub fn der(&self) -> Self {
        let mut r = Self::new();
        unsafe { arb_poly_derivative(&mut r.0, &self.0, PREC) };
        r
    }
    unary!(log, arb_log);
    unary!(exp, arb_exp);
    unary!(cos, arb_cos);
    unary!(atanh, arb_atanh);
    unary!(dig, arb_digamma);
}
pub fn q(v: i64) -> Q {
    Q::from(v)
}
pub fn a(v: i64) -> A {
    A::from(v)
}
pub fn dec(s: &str) -> A {
    A::decimal(s)
}
