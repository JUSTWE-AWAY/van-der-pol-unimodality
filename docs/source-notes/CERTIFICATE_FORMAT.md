# Exact polynomial barrier format for compact VdP shooting

Fix `a=A=4047/2000`, `T=2^30`, `M=2^24`, `Q=2^46`, polynomial degree `p=8`. All are fixed positive integers except `a`. A parameter cell `[l/M,r/M]` is closed. On each shoot `sigma=-1` (upper) or `sigma=+1` (lower), let `t∈[0,1]`, `x=a(1-t²)`, and use the scalar equation

\[
tuu'+u²=2(1-t²)+\sigma2\mu\,[a²(1-t²)^2-1]tu,
\quad u(0)=\sqrt2.
\]

Its right-hand side for `u'` is continuous for `t>0,u>0` and strictly decreasing in `u` on `0<t≤1`. A certificate stores a sequence of positive real polynomials `P(z)=Σ_{j=0}^p c_j z^j/Q` with integer coefficients on segments `t=(t0+H z)/T`, `0≤z≤1`, `H>0`, consecutive integer segment coordinates cover `[0,T]`. Coefficient `c0` of each segment after the first is the **exact integer sum** of the preceding coefficients (continuity). At the first segment the upper `c0²≥2Q²`, lower `c0²≤2Q²`, and both `c0>0`.

Define `h=H/T`. The polynomial residual, multiplied by h, is

\[
 R(z;\mu)=tP P_z+hP^2-2h(1-t^2)
 -\sigma2h\mu\,[a^2(1-t^2)^2-1]tP.
\]

For the minus shoot it must be nonnegative, and for the plus shoot nonpositive. The residual is affine in μ, so checking these polynomial inequalities at **both** endpoints `l/M,r/M` suffices over the entire closed cell. The segment positivity requirement is `P(z)>0` for all `z∈[0,1]`.

For integer implementation set `Z=[t0,H]`, `C=[T²-t0²,-2t0H,-H²]` and `B=A_num²*C²−A_den²*T^4` as polynomials in z (constant subtraction). Set `V=Σ c_j z^j` and `V'=dV/dz`. Multiplying `R(z; k/M)` by the positive common denominator `A_den²*T^6*M*Q²` produces the integer polynomial

```
F = A_den²*T^5*M * (Z V V' + H V²)
  - 2 H * A_den²*T^3*M*Q² * C
  - sigma * 2 H k Q * B Z V.
```

All products above are ordinary polynomial convolutions over integers. Degree is at most `2p=16`. For a polynomial `F(z)=Σ_{j=0}^n f_j z^j` padded to degree n, its Bernstein coefficient `b_k` satisfies the exact identity

\[
\binom nk b_k=\sum_{j=0}^k f_j\binom{n-j}{k-j}.
\]

Thus the sign of each Bernstein coefficient (and hence the uniform sign of the polynomial on `[0,1]`) is checked by integer additions and multiplication only. Strict positivity of V may also be checked by `c0+Σ_{j≥1,min(c_j,0)} c_j>0`; otherwise the verifier uses the degree-p Bernstein coefficients and requires all strictly positive.

At t=1 both endpoint values are exact integers over Q; require `Σ c_j(plus)>Σ c_j(minus)` strictly. Scalar comparison then gives `u_plus(1)≥lower(1)>upper(1)≥u_minus(1)`. Together with the independently checked shooting/return-map bridge this proves the strict amplitude bound on the whole parameter cell. It does not merely test sampled μ values.

## File layout (ASCII text; optionally gzip)

```
ODANI_BERNSTEIN_V1
C <mu_lo_int> <mu_hi_int>
U <initial_minus_c0>
S <H> <c1> ... <c8>
S ...
L <initial_plus_c0>
S <H> <c1> ... <c8>
S ...
E
C ...
E
END
```

Each `C...E` cell contains first the upper minus and then lower plus shoot. The `S` line omits `c0` because it is forced by continuity. A complete cover lists adjacent cells in increasing order with equal touching endpoints and a terminal `END`. The checker accepts a specified exact interval only after all inequalities, endpoint gaps, segment counts and contiguous parameter cells verify. The generator is heuristic and may bisect failed cells; only the independent integer checker is proof evidence.
