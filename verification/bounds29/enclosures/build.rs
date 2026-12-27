use std::{env, path::PathBuf, process::Command};
fn main() {
    let pkg = |flag: &str| {
        let r = Command::new("pkg-config")
            .args([flag, "flint"])
            .output()
            .unwrap();
        assert!(r.status.success(), "FLINT development files missing");
        String::from_utf8(r.stdout).unwrap()
    };
    let header = PathBuf::from(env::var_os("OUT_DIR").unwrap()).join("ffi.rs");
    assert!(Command::new("bindgen")
        .arg("wrapper.h")
        .args(["--no-doc-comments","--no-layout-tests","--allowlist-function","(arb|fmpq)(_poly)?_(init|clear|degree|set.*|get_coeff.*|add|sub|mul|div|scalar_div.*|pow.*|derivative|compose|zero|one|exp|log|cos|atanh|digamma|sqrt|const_pi|const_euler|gt|lt|cmp.*|union|is_positive|is_zero|print.*|taylor_shift|shift.*|truncate|evaluate.*|reverse)","--output"])
        .arg(&header).arg("--").args(pkg("--cflags").split_whitespace()).status().unwrap().success());
    println!(
        "cargo:rustc-link-search=native={}",
        pkg("--variable=libdir").trim()
    );
    println!("cargo:rustc-link-lib=flint");
    println!("cargo:rerun-if-changed=wrapper.h");
    println!("cargo:rerun-if-changed=build.rs");
}
