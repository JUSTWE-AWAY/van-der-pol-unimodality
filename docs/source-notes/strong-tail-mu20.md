# Effective derivative sign at the strong end

Here is an exact argument for \(A'(\mu)<0\) on \(\mu\ge20\), conditional only on the amplitude range \(2\le A(\mu)\le4047/2000\) and the normalized shooting reduction. The frozen upper-bound proof and the known lower-bound theorem of Liu–Zhuang supply that amplitude range. Section 6 also derives its lower endpoint internally on this strong interval.

## 1. Scaled shoots and sensitivities

Fix amplitude \(a\in[2,4047/2000]\). On \(0\le x\le a\) put \(s=a-x\), \(\varepsilon=\mu^{-2}\), \(p_\sigma=V_\sigma/\mu\), and \(z_\sigma=\partial_\varepsilon p_\sigma\) at fixed \(a\). For \(s>0\),
\[
p_\sigma'=\varepsilon x/p_\sigma+\sigma(x^2-1),\qquad
z_\sigma'=x/p_\sigma-\varepsilon x z_\sigma/p_\sigma^2 .
\]
These spatial derivatives use increasing \(s\). The analytic square-root departure has \(p_\sigma=\sqrt{2a\varepsilon s}+O(s)\) and \(z_\sigma=\sqrt{a/(2\varepsilon)}\sqrt{s}+O(s)\) at fixed \(\varepsilon>0\), so both functions vanish at \(s=0\). The linear sensitivity equation with nonnegative forcing therefore gives \(z_\sigma\ge0\). It also gives \(z_+(s=a)\le\int_0^a x/p_+(a-x)\,dx\), by integrating from \(s>0\) and taking the initial term to zero.

At \(G(a,\mu)=0\), the identity \(G=(\mu/a)(p_+(a)-p_-(a))\) yields
\[
G_\mu(a,\mu)=-\frac{2\mu^{-2}}a\{z_+(a)-z_-(a)\}.
\]
It suffices to bound \(z_-(a)>z_+(a)\) uniformly over the stated amplitude range.

## 2. The upper bound for the plus sensitivity

Write \(f(x)=x^3/3-x\). The plus speed is at least \(f(a)-f(x)\) by integrating its first derivative. On \(x\ge1\) it is also at least \(\sqrt{\varepsilon(a^2-x^2)}\) by integration of \((p_+^2)'\ge2\varepsilon x\). For \(x\in[0,1]\), \(f(x)\le0\), hence \(p_+\ge f(a)\ge2/3\) and this piece contributes at most \(3/4\) to the sensitivity integral.

For \(0<s\le s_0=4\varepsilon/9\), \(a+x\ge4-s_0>(199/100)^2\), and \(a<81/40\). The square-root estimate gives an integral from \(s=0\) to \(s_0\) at most \(270/199<7/5\). For \(s_0\le s\le a-1\), put \(b=(a^2+ax+x^2)/3-1\). Then \(b\ge4/3\) and \(f(a)-f(x)=sb\). An exact identity gives
\[
\frac{x}{sb}=\frac{a}{(a^2-1)s}
             +\frac{1-as/3}{(a^2-1)b}
 \le\frac{2}{3s}+\frac14 .
\]
Thus this portion is at most \((2/3)\log((a-1)/s_0)+(a-1)/4\). Use \(a-1<41/40\) and \(\log(369/160)<17/20\); the latter follows from the positive Taylor sum for the exponential through order three. Combining all pieces gives
\[
 z_+(a)<3+\frac43\log\mu .
\]
All strict rational comparisons are checked by the accompanying verifier.

## 3. Monotonicity of the minus speed and sensitivity

Before the fold \(x=1\), the increasing-in-\(s\) curve \(\varepsilon x/(x^2-1)\) is an upper barrier for the minus speed. At contact \(p_-'=0\) and the barrier is strictly increasing. After the fold \(p_-'>0\) follows directly. Thus \(p_-'\ge0\) everywhere. With \(c=\varepsilon x/p_-^2\), set \(Q=\varepsilon z_- -p_-\). Then \(Q'=-cQ-p_-'\), so \(Q\le0\) by variation of constants from the vanishing departure limit; hence \(z_-'\ge0\) through the whole positive half-plane.

Before the fold put \(J=2\varepsilon z_- -p_-\). Then \(J'=-cJ+(x^2-1)\), which gives \(J\ge0\) from the vanishing limit. This establishes \(\varepsilon z_-\ge p_-/2\) at the fold.

## 4. Uniform scaled fold speed bounds

Let \(\delta=\varepsilon^{1/3}\le1/7\), \(r=(1-x)/\delta\), \(P=p_-/\delta^2\), and \(Z=\delta z_-\). Use \(r\) as the increasing variable. The equations are
\[
 P'=(1-\delta r)/P+2r-\delta r^2,\qquad
 Z'=(1-\delta r)(P-Z)/P^2 .
\]
The initial \(r=(1-a)/\delta\) is at most \(-7\). On \(r<0\) the moving barrier gives \(P\le(1-\delta r)/(-2r+\delta r^2)\le1/(-r)\), so the perturbation \(\delta(-r/P-r^2)\) in the first equation is nonnegative. Compare with \(L(r)=1/(-2r+4/3)\). Its derivative is at most \(4/3=1/L+2r\). On the region where \(L-P>0\) this difference has derivative at most \(-(L-P)/(LP)\). Both \(L\) and \(P\) are at most \(1/(-r)\), so the positive part of the difference decays with rate at least 16 on \([-5,-4]\), and is nonincreasing thereafter up to zero. Its initial value is at most \(1/10\), and \(\exp(16)>2^{16}\). Thus \(P(0)>37/50\).

At \(r=-5/8\), the moving barrier gives \(P\le61/70\). For \(-5/8\le r\le0\), \((P^2)'\le2(1-\delta r)\le61/28\). Integrating over width \(5/8\) gives \(P(0)<3/2\). The bound \(J\ge0\) then gives \(Z(0)\ge P(0)/2>37/100\).

On \(0\le r\le5\), integration of the positive term and the drift yields the two lower bounds
\[
 P\ge \sqrt{(37/50)^2+2r-r^2/7},\qquad
 P\ge 37/50+r^2-r^3/21.
\]
For the upper bound subtract \(r^2-\delta r^3/3\) from \(P\). The remainder is positive and has derivative \((1-\delta r)/P\); its square has derivative at most \(2\). Hence \(P\le r^2+\sqrt{9/4+2r}\).

## 5. A finite rational lower bound for the scaled sensitivity

The verifier uses 192 cells on \([0,5]\). On each cell it finds rational \(L_i\le P\le U_i\) by the previous section, using directed rational square-root bounds. The lower bounds are increasing in \(r\) on this interval, and the upper bound is also increasing. Thus the lower bound may be calculated at the left endpoint and the upper bound at the right endpoint. It starts with \(Z(0)\ge37/100\) and compares \(Z\) to an affine lower barrier \(q\) whose initial value is the previous certified lower endpoint. Given \(q\ge0\), the minimum of \((P-q)/P^2\) for \(P\in[L_i,U_i]\) is attained at an endpoint. Indeed its derivative in \(P\) has the sign of \(2q-P\), so any interior turning point is a maximum. The verifier checks both endpoint inequalities at the maximum of the affine \(q\), including positivity of both right sides. Therefore the actual vector field is at least that affine slope at comparison contact. The lower value at the right endpoint is rounded downward for the next cell. Exact arithmetic proves \(Z(5)>191/200\).

Since \(z_-'\ge0\) in increasing \(s\), this gives \(z_-(a)>(191/200)\mu^{2/3}\). At \(\mu=20\) the latter exceeds seven, using \(20^{2/3}>147/20\). The upper bound for \(z_+(a)\) is below seven there because \(\log20<3\), verified by the exponential Taylor sum through order eight. The difference \((191/200)\mu^{2/3}-3-(4/3)\log\mu\) is strictly increasing for \(\mu\ge20\), by its explicit derivative. This proves \(G_\mu>0\) at every true root, so \(A'<0\) throughout \(\mu\ge20\).

## 6. Internal justification of the lower amplitude for \(\mu\ge20\)

At fixed \(a=2\) as \(\varepsilon\downarrow0\), \(p_+(a)=f(2)+\varepsilon\int_0^2 x/p_+(2-x)\,dx\to2/3\) by the integral bound above. For the minus shoot, \(p_-(x=1)\le(3/2)\delta^2\). After subtracting \(I(x)=2/3-x+x^3/3\) for \(x\le1\), the square of the positive remainder has derivative at most \(2\varepsilon x\) in \(s\). Therefore \(p_-(a)\to2/3\) as well. Their difference starts at limit zero and has strictly negative \(\varepsilon\)-derivative throughout \(0<\varepsilon\le1/400\). Thus \(G(2,\mu)<0\) there. The frozen upper-bound proof gives a strict positive shooting mismatch at \(a=4047/2000\). Continuity in \(a\) yields a zero strictly between the endpoints. The joining of the two half-trajectories gives an actual periodic orbit, and its uniqueness identifies this zero with \(A(\mu)\). This establishes the amplitude enclosure used in the tail without an external amplitude lower certificate.

The stage currently certifies the mathematical tail through exact rational comparison. The Lean version must be checked separately.

