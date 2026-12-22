\\ Compute exact Euler-factor table for L_{K_6}(s, psi) on E = 54b1 and E = 79a1
\\ (verified against PARI's bnr lfunan through 200), then stream primes p in (200, 5,000,000]
\\ and bin Taylor moments of log L_p(p^-w, psi) for certified Arb quadrature at Re(w) = 5.
\\ Run: gp -fq --default parisizemax=2G --default breakloop=0 hecke5_family_moments.gp

orbit_factor(tr, det, is_scalar, pow_chi) = {
  my(A, seen = vector(6, i, 0), fac = 1);
  if(is_scalar,
    my(s = (3*tr) % 5);
    A = [s, 0; 0, s];
  ,
    A = [0, (-det)%5; 1, tr%5];
  );
  my(lines = [[1,0],[0,1],[1,1],[1,2],[1,3],[1,4]]);
  my(dlog = [0, 1, 3, 2]);
  for(idx = 1, 6,
    if(seen[idx], next);
    my(cur = idx, vec = lines[idx], r = 0);
    while(1,
      seen[cur] = 1;
      r++;
      my(nx = (A[1,1]*vec[1] + A[1,2]*vec[2]) % 5,
         ny = (A[2,1]*vec[1] + A[2,2]*vec[2]) % 5);
      vec = [nx, ny];
      my(nxt = 0, scale = 0);
      for(j = 1, 6,
        if((nx*lines[j][2] - ny*lines[j][1]) % 5 == 0,
          nxt = j;
          if(lines[j][1] != 0, scale = (nx * lift(Mod(lines[j][1],5)^-1)) % 5,
                               scale = (ny * lift(Mod(lines[j][2],5)^-1)) % 5);
          break;
        );
      );
      cur = nxt;
      if(cur == idx,
        my(a = scale, D = lift(Mod(det, 5)^r));
        my(val = (lift(Mod(a, 5)^-1) * D * D) % 5);
        fac *= (1 - I^(pow_chi * dlog[val]) * 'T^r);
        break;
      );
    );
  );
  fac;
};

stream_curve(name, ainvs, out_path, PMAX, pow_chi) = {
  my(E = ellinit(ainvs), N = ellglobalred(E)[1], ps = factor(5*N)[,1]~);
  my(f5 = subst(elldivpol(E, 5), x, y));
  my([K12_nf, X] = nfinit(f5));
  my(P6 = polredbest(nfsubfields(K12_nf, 6)[1][1]));
  my(K6 = bnfinit(nfinit([P6, ps]), 1));
  my(a1=E.a1, a2=E.a2, a3=E.a3, a4=E.a4, a6=E.a6);
  my(rhs = 4*X^3 + (a1^2+4*a2)*X^2 + (2*a1*a3+4*a4)*X + (a3^2+4*a6));
  my(relpol);
  if(pow_chi == 1,
    my(P24_1 = polredbest(rnfequation(K12_nf, x^2 - 5*rhs)));
    relpol = nffactor(K6.nf, P24_1)[1, 1];
  ,
    relpol = nffactor(K6.nf, subst(polredbest(f5), y, x))[1, 1];
  );
  my(cond = rnfconductor(K6, relpol));
  my(bnr = cond[2], H = cond[3], chars = bnrchar(bnr, H), chi, target_ord = if(pow_chi == 1, 4, 2));
  for(i = 1, #chars, if(charorder(bnr, chars[i]) == target_ord, chi = chars[i]; break));
  my(L = lfuncreate([bnr, chi]), an = lfunan(L, 200));

  my(P6x = subst(P6, y, x), matched = -1);
  for(cf = 0, 1,
    my(ok = 1);
    forprime(p = 2, 200,
      if((5*N) % p == 0, next);
      my(tr = ellap(E, p) % 5, det = p % 5, is_sc = 0, fac, ser, k = 1, pk = p);
      if((tr*tr - 4*det) % 5 == 0, is_sc = (#idealprimedec(K6.nf, p) == 6));
      fac = orbit_factor(tr, det, is_sc, pow_chi);
      if(cf, fac = conj(fac));
      ser = 1 / (fac + O('T^8));
      while(pk <= 200,
        if(abs(polcoeff(ser, k) - an[pk]) > 1e-10, ok = 0; break(2));
        k++; pk *= p;
      );
    );
    if(ok, matched = cf; break);
  );
  if(matched < 0, error("Euler table mismatch for ", name));
  print(name, " (pow=", pow_chi, "): Euler table VERIFIED against bnr lfunan through 200 (conj_flag=", matched, ")");

  my(T_re = matrix(40, 2), T_im = matrix(40, 2));
  for(is_sc = 0, 1,
    for(det = 1, 4,
      for(tr = 0, 4,
        if(is_sc && (tr*tr - 4*det) % 5 != 0, next);
        my(code = tr + 5*(det - 1) + 20*is_sc, fac = orbit_factor(tr, det, is_sc, pow_chi));
        if(matched, fac = conj(fac));
        my(lg = -log(fac + O('T^3)));
        for(k = 1, 2,
          my(ck = k * polcoeff(lg, k));
          T_re[code+1, k] = real(ck);
          T_im[code+1, k] = imag(ck);
        );
      );
    );
  );

  my(NBINS = 600, MORD = 14, Mom_re = matrix(NBINS, MORD+1), Mom_im = matrix(NBINS, MORD+1));
  my(disc6 = abs(poldisc(P6x)), t0 = getwalltime(), cnt = 0);
  forprime(p = 201, PMAX,
    cnt++;
    my(tr = ellap(E, p) % 5, det = p % 5, is_sc = 0, code);
    if((tr*tr - 4*det) % 5 == 0 && disc6 % p != 0,
      is_sc = (poldegree(gcd(Mod(Mod(1,p)*x, P6x*Mod(1,p))^p - x, P6x*Mod(1,p))) == 6);
    );
    code = tr + 5*(det - 1) + 20*is_sc;
    my(lp = log(p), b = floor(lp * 32), uc = (b + 0.5)/32.0, dl = lp - uc);
    my(w = p^(-5.0), cre = T_re[code+1, 1]*w, cim = T_im[code+1, 1]*w, pw = 1.0);
    for(m = 0, MORD,
      Mom_re[b+1, m+1] += cre * pw;
      Mom_im[b+1, m+1] += cim * pw;
      pw *= dl / (m + 1);
    );
    if(p <= 2000,
      my(w2 = p^(-10.0)/2.0, cre2 = T_re[code+1, 2]*w2, cim2 = T_im[code+1, 2]*w2,
         lp2 = 2*lp, b2 = floor(lp2 * 32), uc2 = (b2 + 0.5)/32.0, dl2 = lp2 - uc2, pw2 = 1.0);
      for(m = 0, MORD,
        Mom_re[b2+1, m+1] += cre2 * pw2;
        Mom_im[b2+1, m+1] += cim2 * pw2;
        pw2 *= dl2 / (m + 1);
      );
    );
  );
  print(name, ": streamed ", cnt, " primes (201..", PMAX, ") in ", getwalltime() - t0, " ms");
  my(fh = fileopen(out_path, "w"));
  for(b = 0, NBINS-1,
    my(nz = 0);
    for(m = 0, MORD, if(Mom_re[b+1, m+1] != 0 || Mom_im[b+1, m+1] != 0, nz = 1; break));
    if(nz,
      my(line = Str(b));
      for(m = 0, MORD, line = Str(line, " ", Mom_re[b+1, m+1], " ", Mom_im[b+1, m+1]));
      filewrite(fh, line);
    );
  );
  fileclose(fh);
};

{
stream_curve("54b1", [1, -1, 1, 1, -1], "hecke5_54b1_moments.txt", 5000000, 1);
stream_curve("79a1", [1, 1, 1, -2, 0],  "hecke5_79a1_moments.txt", 5000000, 1);
stream_curve("79a1_chi2", [1, 1, 1, -2, 0], "hecke5_79a1_chi2_moments.txt", 2000000, 2);
}
quit;
