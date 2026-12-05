# Exact triangular barriers for the root tube and parameter derivative

## 1. Analytic shooting and regularity

Write β=a²>3, c(t)=1−t², B=βc²−1, and σ∈{−1,+1}. The scaled shoot is obtained from x=a(1−t²), V=−x'=a t u:

    t u u' + u² = 2c + σ 2μ B t u,    u(0)=sqrt(2).                 (1)

Both physical shoots from (a,0), with original and opposite damping, reach x=0 with strictly positive V. In the right half-plane a first subsequent zero of v=x' is impossible, since at such a zero v'=-x<0. For original positive damping, if the decreasing x has limiting x*>0 before arrival, Vdot≥x*−K V for a fixed K>0 gives an eventual positive speed lower bound; if x*=0, eventually x<1 and Vdot=x+μ(1−x²)V>0. Neither permits an infinite-time bounded x decrease. For the opposite damping, the spatial equation dV/d(a−x)=x/V+μ(x²−1) gives V(x)≥μ(f(a)−f(x)), f(x)=x³/3−x. This is strictly positive for 0≤x<a because a>sqrt(3), also excluding infinite-time stalling. In both cases a linear-in-V upper bound holds while 0≤x≤a, so finite escape cannot occur before crossing. Smooth ODE uniqueness excludes a zero-speed crossing at the equilibrium. The original backward arc from (−a,0) is the opposite-damping shoot after x reflection and time reversal.

Near physical departure τ=0, Taylor's integral form gives

    (a−x(τ))/(a τ²) = −(1/a) ∫_0^1 (1−r) x''(rτ) dr.

It extends smoothly in τ,a,μ with value 1/2 at zero, because x(0)=a, x'(0)=0, x''(0)=−a. Thus the signed coordinate t=τ sqrt((a−x)/(aτ²)) has nonzero derivative at zero and a smooth parameter-dependent inverse. The analogous removable factor τ in V makes u=V/(a t) smooth at zero. On the remainder of the arc V>0 gives smooth local inverse time, including through x=0. Ordinary smooth dependence of ODE solutions therefore gives smooth u in t,β,μ on the closed time domain, locally in each positive parameter pair. These are analytic arguments, not assumptions inferred from the finite coefficients.

At fixed β put p=∂μu and z=∂²_μu. The derivatives obey

    p' = −(1+2c/u²)p/t + σ2B,
    z' = −(1+2c/u²)z/t + 4c p²/(t u³).

Set r=p/t and s=z/t². At zero p=z=0. Differentiating (1) in t at zero gives u'(0)=σ(2/3)μ(β−1), which is linear in μ, so also z'(0)=0. The removable quotients r,s extend smoothly and satisfy

    t r' = −(2+2c/u²)r + σ2B,       r(0)=σ(2/3)(β−1),
    t s' = −(3+2c/u²)s + 4c r²/u³,  s(0)=r(0)²/(2 sqrt(2)).        (2)

The two initial values follow directly by taking t↓0 in (2). At t=1 the actual first and second μ variations are r(1) and s(1).

## 2. One-sided comparison and exact rectangle coverage

A continuous trial P that starts above the true scalar state and is a differential supersolution stays above it when the scalar RHS decreases in the state. If true−P were positive at some later point, its derivative is nonpositive wherever positive; take the last nonpositive point before that point and apply the mean-value theorem on the remaining subinterval. Thus only continuity at the two ends is required, including singular t=0. The lower case is analogous. Exact adjoining seam values propagate the inequalities. For u the RHS decreases on positive u; for r and s with their true predecessor states fixed, it is linear in the corresponding state with strictly negative slope.

For a closed cell [μL,μU] choose β rectangle [βL,βU] with βL>3, and exact grid midpoint μc. Four positive speed barriers per shoot have the following meanings:

| Curve index | Scope | Minus σ=−1 | Plus σ=+1 |
|---|---|---|---|
| 0 | whole rectangle, lower | at βU | at βL |
| 1 | whole rectangle, upper | at βL | at βU |
| 2 | βL, μc | lower | upper |
| 3 | βU, μc | upper | lower |

The speed residual of P is D_u=tPP'+P²−2c−σ2μB tP. Upper means D_u≥0, lower D_u≤0. Its β coefficient is −σ2μc²tP, of fixed sign for μ>0 and positive P, so the adverse β endpoint in the table suffices. At that endpoint D_u is affine in μ; both cell endpoints are checked. The two root witnesses are at the single μc. Initial square inequalities P(0)²≥ or ≤2 with P(0)>0 and the comparison principle establish all four claims. In particular index 0/1 bound the true u everywhere in the rectangle, independently of any root claim.

Indices 4 and 5 are lower and upper envelopes of r throughout the rectangle. For candidate R the residual is

    D_r = u²(t R' +2R−σ2B)+2cR.                                    (3)

For want=+1 (upper) or −1 (lower), the adverse β is βU if σ·want>0, βL otherwise; the β coefficient is −σ2c²u². At that β the residual is affine in u². The two positive certified u envelopes give the endpoints of this interval, so the two residual signs suffice. Exact initial r inequalities use the adverse endpoint of σ(2/3)(β−1). No positivity of a first-variation candidate is required.

Let H_L=r_plus_lower(1)−r_minus_upper(1), H_U=r_plus_upper(1)−r_minus_lower(1). Then H_L≤G_μ≤H_U throughout the rectangle before any root location is asserted.

## 3. Second variation on TRANS cells

Index 6 is s upper for minus and s lower for plus. For trial S and true predecessor states, its residual is

    D_s = u³(t S'+3S)+2c u S−4c r².                                 (4)

At any t write u=(1−θ)U_l+θU_h, r=(1−η)R_l+ηR_h for θ,η∈[0,1] using the already-proven envelopes. In normalized degree-3 Bernstein basis in θ, u³ has coefficients Uprod_k=(U_l³,U_l²U_h,U_lU_h²,U_h³); degree-elevated u has coefficients ((3−k)U_l+kU_h)/3. For degree2 in η, r² has coefficients Rprod_j=(R_l²,R_lR_h,R_h²). Thus the twelve tensor Bernstein coefficient polynomials in time are

    Uprod_k(t S'+3S)+2c S((3−k)U_l+kU_h)/3−4c Rprod_j,
                                               k=0..3, j=0..2.     (5)

All are tested with the desired sign. Their nonnegative basis weights sum to one, so this proves the sign of (4) for actual u,r, regardless of signs of the first variations. Initial s depends increasingly on β>3; the exact square inequality 8 S(0)²≥ or ≤r(0)^4 with the appropriate β endpoint proves the initial bound when S(0)≥0; a negative lower bound is automatically valid. Comparison gives J_L=s_plus_lower(1)−s_minus_upper(1)≤G_μμ throughout the rectangle. No second derivative claim is needed on the outer cells.

## 4. Certified root tube and unimodality implication

At μc the root witnesses give G(sqrt(βL),μc)≤L0=U_plus^(2)(1)−U_minus^(2)(1), and G(sqrt(βU),μc)≥U0=U_plus^(3)(1)−U_minus^(3)(1). Let D_H=max(|H_L|,|H_U|), d=max(μc−μL,μU−μc). The mean-value theorem at either fixed β endpoint gives |G(β,μ)−G(β,μc)|≤D_H d using the same H certificate. Therefore −L0−D_H d>0 and U0−D_H d>0 are exactly sufficient strict tests for both root signs throughout the closed μ cell. This is noncircular: H was established for all β in the rectangle independently of the root. It avoids the otherwise severe cancellation loss of separate speed perturbations.

For β>3 and μ>0, the β derivative q=∂βu obeys `(tq)'=−[2c/(t u²)](tq)+σ2μt c²`. The weighted start value is zero. Variation of constants from ε>0, then ε↓0, shows its sign is σ: the initial multiplier is at most one and εq(ε)→0; the forcing has fixed sign and is strictly nonzero on (0,1). Integrating on any fixed compact subinterval of (0,1) gives q_plus(1)>0, q_minus(1)<0. Thus G_β>0 and G_a=2a G_β>0. Strict root signs and continuity locate a unique β root. At a zero of G the original forward and reflected backward shoots have precisely equal state at x=0; smooth uniqueness joins them into a descending arc from a to −a, and odd symmetry closes a nonconstant periodic orbit. Classical uniqueness identifies it as the actual limit cycle, hence β=A(μ)². The implicit-function theorem gives smooth A, with A'=−G_μ/G_a and, at any zero of A', A''=−G_μμ/G_a.

Consequently INC requires H_U<0, DEC requires H_L>0, TRANS requires J_L>0. The adjacent closed flanks give A'>0 at the left and A'<0 at the right transition endpoints. Inside the transition each zero of A' has A''<0. There is a zero by continuity and it is unique: if F=A' had two such zeros, it is negative immediately after the first and positive immediately before the second. Between them the first point where F ceases to be negative is a zero with nonnegative left difference quotient, contradicting F'<0 there. With the weak and strong tails, this yields strict global increase then strict global decrease.

## 5. Integer normalization and data format

The local coordinate is t=(t0+Hz)/T, 0≤z≤1, h=H/T, T=2^30. Degree d=8 power polynomials have integer coefficients divided by Q=2^48. μ ticks use M=5·2^22; β ticks X=2^30. Integer polynomials Z=t0+Hz, C=T²−Z², B=b C²−X T⁴ (b/X=β). Let V be integer u coefficients, W be integer r/s coefficients, prime here in z. The positive scalings of h times the residuals are exactly

```
F_u = X*T^5*M*(Z*V*V' + H*V²) - 2*H*X*T^3*M*Q²*C
      -sigma*2*H*mu_tick*Q*B*Z*V
    = (X*T^6*M*Q²)*h*D_u.
F_r = X*T^4*V²*(Z*W' + 2*H*W) - sigma*2*H*Q*V²*B
      +2*H*X*T²*Q²*C*W
    = (X*T^5*Q³)*h*D_r.
F_s(k,j) = 3*T²*Vprod_k*(Z*W' + 3*H*W)
           +2*H*Q²*C*W*((3-k)*V_lo+k*V_hi)
           -12*H*Q²*C*Rprod_j
    = (3*T³*Q^4)*h*(tensor coefficient (5)).
```

The primary checker actually computes 2*F_u via (V²)'=2VV', an additional positive factor. Degrees respectively ≤16, ≤24, ≤32. For an integer power polynomial coefficient f_j padded to degree n, the Bernstein numerator at k is Σ_{j≤k} f_j choose(n−j,k−j); it has the same sign as the normalized coefficient. This follows by expanding z^j(z+(1−z))^(n−j). The independent audit constructs rational polynomial residuals directly rather than using the scaling formulas and uses the common n! Bernstein scale Σ f_j choose(k,j) j! (n−j)!, so arithmetic is checked independently.

```
ODANI_UNIMODAL_V1
C <muL> <muU> <betaL> <betaU> <INC|TRANS|DEC>
N -1 <initial coefficients in curve-index order>
S <H> <c1...c8 of each curve consecutively>
S ...
N 1 <initial coefficients...>
S ...
E
C ...
END
```

The next omitted c0 of each curve is its previous exact integer coefficient sum. Time widths must be positive and sum to T per shoot; parameters and β range are valid, and adjacent cells must touch exactly. Endpoint H values have denominator Q; root margins denominator M Q. The two standalone exact checkers ignore the floating predictor and local Taylor generator. This is uniform continuum evidence, not an inference from sampled parameter values.
