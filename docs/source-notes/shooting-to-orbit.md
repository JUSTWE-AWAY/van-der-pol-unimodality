# From the scalar speed comparison to the periodic-orbit bound

Fix μ>0. Write the physical-time system as x'=v and v'=−x−μ(x²−1)v. Put a=4047/2000 and f(x)=x³/3−x.

## The two scalar shoots

From (c,0) with c>0 start the trajectory in physical time. Since v'(0)=−c, it leaves with v<0 and x decreasing. As long as x>0, v cannot first reach zero from below, because at such a zero v'=−x<0. For c=a consider also the trajectory for damping −μ with the same initial state. Its positions on x>0 are the reflection and time reversal of the original backward trajectory from (−a,0).

For c=a write V=−v, s=a−x and sign σ=−1 for original damping and +1 for the second shoot. After departure V>0. Dividing by ds/dtime=V gives
\[
 dV_\sigma/ds=x/V_\sigma+\sigma\mu(x^2-1).
\]
Near either departure, ordinary Taylor expansion in its forward time τ gives \(a-x=(a/2)\tau^2+O(\tau^3)\) and \(V=a\tau+O(\tau^2)\). Thus the change \(s=a t^2,\ V=a t u_\sigma(t)\) gives a continuous \(u_\sigma(0)=\sqrt2\). On 0<t≤1 it gives
\[
 t u_\sigma u_\sigma'+u_\sigma^2=2(1-t^2)+\sigma\,2\mu B(t)t u_\sigma,
 \qquad B(t)=a^2(1-t^2)^2-1.
\]
The primes here are in t. The identity at t=1 means the value at x=0.

Both shoots reach x=0 with positive V. For the plus shoot the spatial differential identity integrated from departure gives \(V_+(x)\ge\mu(f(a)-f(x))>0\) for \(0\le x<a\). The integration from s=0 is valid by the square-root asymptotic. The integrand \(x/V\) is nonnegative. The explicit lower bound forces arrival: an orbit remaining in the right half-plane must have a limit \(x_*\in[0,a)\) by monotonicity, while its speed eventually has a strictly positive lower bound because \(f(a)>0\) and \(f(a)>f(x)\) for x<a. The original positive-damping shoot from any c>0 also arrives. If its limiting x is strictly positive, then \(\dot V=x-\mu(x^2-1)V\ge x_*-\kappa V\) for \(\kappa=1+\mu\max(c^2-1,0)\), giving an eventual positive lower bound. If the limiting x is zero, then eventually x<1, so \(\dot V\ge x>0\), again forcing arrival. While 0≤x≤c, V obeys a linear-in-V upper bound so finite-time noncontinuation cannot occur before crossing.

## The first negative turning point

In the original system, let \(R_\mu(c)>0\) be minus the x-coordinate of the first negative turning point following (c,0). After crossing x=0 and before the turn the trajectory has \(v<0\). If it reaches x≤−1, then \(\dot V=x-\mu(x^2-1)V\le-1\) until the turn, which occurs in finite time. If it stays in −1<x<0 indefinitely, its integral of \(V=-\dot x\) over time is finite. Fix a late time after which \(x\le-b<0\). There is a later instant with \(0<V<b/(2\mu)\); in that speed range \(\dot V\le-b+\mu V<-b/2\). It cannot exit the range upwards and must reach zero in finite time. Again V cannot blow up on a finite part with bounded x. At the actual turn \(v'=R_\mu(c)>0\).

Both departure and arrival are transverse in v, and v has a definite strictly negative sign between them. Continuous dependence of solutions and the implicit function theorem at the arrival therefore give continuity of \(R_\mu(c)\) for c>0. The first-event designation is stable because departures have strictly negative \(v'\) and v is bounded away from zero on each compact middle subinterval of the original segment.

## Using the strictly ordered speeds

If \(u_+(1)>u_-(1)\), the forward trajectory at x=0 has strictly smaller speed than the original backward trajectory from (−a,0). Both are graphs \(V(x)>0\) on their overlapping negative-x interval before the respective turn. They obey \(dV/dx=-x/V+\mu(x^2-1)\), so local uniqueness on V>0 prevents intersection. If the forward turn were below −a, V would have to remain positive at x=−a, contradicting comparison with the other graph tending to zero. If that turn were exactly at −a, uniqueness of the smooth original ODE through (−a,0) would identify the backward curves, contradicting the strict comparison at x=0. Hence \(R_\mu(a)<a\).

The initial amplitude c=1/2 gives \(R_\mu(c)>c\). If the next negative turn had magnitude at most c, the whole descending segment would stay in |x|≤c and its energy \(E=(x^2+v^2)/2\) would increase strictly from one turn to the other, since \(E'=\mu(1-x^2)v^2\) and v<0 in the interior. This contradicts the claimed smaller final amplitude. The intermediate value theorem then gives \(c_*\in(1/2,a)\) with \(R_\mu(c_*)=c_*\). The vector field is odd, so reflecting this descending segment through the origin supplies its return half. The joined orbit is a nonconstant periodic solution with \(\max|x|=c_*<a\). The classical van der Pol uniqueness of the nonconstant periodic orbit identifies this with \(\Gamma_\mu\).

## Optional stronger comparison without invoking uniqueness

The same comparison also excludes every large periodic orbit. The half-map \(R_\mu(c)\) is strictly increasing in c: for \(c_2>c_1>0\), the larger departure has strictly positive speed upon first reaching x=c₁. In the common descending domain it remains above the smaller speed by uniqueness, so its first negative turn has at least the magnitude of the smaller; equality would make the two descending segments coincide by backward uniqueness at the common turn. That would require the larger trajectory to have zero speed at the smaller positive maximum, a contradiction.

Also \(R_\mu(c)/c\) is nonincreasing in c. Scale x=c q, V=c W and set s=1−q. Then \(W'(s)=q/W-\mu(c^2q^2-1)\), with common initial W(0)=0. For \(c_2>c_1\), on the common domain the difference \(Z=W_2-W_1\) satisfies
\[
 Z'=-\frac{q}{W_1W_2} Z-\mu(c_2^2-c_1^2)q^2 .
\]
On q≥0 compare using the integrating factor from any positive departure time and then let it tend to zero: the multiplier over any forward interval is at most one and Z tends to zero. This gives Z≤0. On q<0 a difference initialized with Z≤0 stays nonpositive by the integrating-factor formula on compact interior subintervals. Taking limits at the earlier turn gives the stated normalized order. A periodic orbit has finitely many transverse extrema, alternating in sign (a simultaneous zero is the equilibrium), and consecutive absolute extrema are iterates of \(R_\mu\) by oddness. Iterates of a strictly increasing map cannot return to their starting point unless it is a fixed point. Thus any periodic orbit has amplitude A with \(R_\mu(A)=A\). For A≥a we would instead have \(R_\mu(A)/A\le R_\mu(a)/a<1\). This independently excludes all periodic orbits of amplitude at least a.

