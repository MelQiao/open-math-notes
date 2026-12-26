\\ The i-th row supplies the factors for index 2i-1 after removing
\\ the rows for its proper divisors. Products are checked from scratch.
check() = {
  my(rows = readvec("factors.txt"));
  if (#rows != 202, error("missing factor rows"));
  for (i = 1, #rows,
    my(k = 2*i-1, v = List(), t = 1);
    for (j = 1, #rows[i],
      my(p = rows[i][j], c = primecert(p));
      if (p <= 2 || !c || !primecertisvalid(c), error("uncertified factor ", p));
      if (if(type(c) == "t_INT", c, c[1][1]) != p, error("certificate mismatch"));
    );
    fordiv (k, d,
      my(z = rows[(d+1)/2]);
      for (j = 1, #z, t *= z[j]; listput(v,z[j]));
    );
    if (t != 2^k+1, error("wrong factorization for ", k));
    print1(k);
    for (j = 1, #v, print1(" ", v[j]));
    print();
  );
}
check()
