# Analytic reduction of the unimodality problem

For \(a>\sqrt3\) and \(\mu>0\), both shoots in WORKPLAN.md cross \(x=0\) with strictly positive speed, by the previously audited amplitude argument. In the reversed shoot this uses
\[
V_+(x)\ge\mu(f(a)-f(x))>0,\quad f(x)=x^3/3-x,\quad 0\le x<a.
\]
The forward shoot cannot approach zero asymptotically on \(x>0\): if its limit is positive, its speed has a positive eventual lower bound, and if the limit is zero, \(\dot V=x-\mu(x^2-1)V>0\) eventually. At \(\mu=0\) there is also a transverse crossing by the exact harmonic solution.

On \(0<t\le1\) analytical dependence on \((a,\mu,t)\), locally at a given positive shoot, follows from analytic ODE solutions and inversion of the position along the strictly negative-velocity trajectory. For \(t=0\), let \(\tau\) denote time from the positive turning point. The analytic departure laws have
\[
a-x(\tau)=\tau^2 H(\tau,a,\mu),\qquad V(\tau)=\tau K(\tau,a,\mu)
\]
with \(H(0,a,\mu)=a/2\) and \(K(0,a,\mu)=a\). Hence \(t=\tau\sqrt{H/a}\) has nonzero derivative \(1/\sqrt2\) at zero and an analytic inverse. Also \(V/(at)=K/(a\sqrt{H/a})\) extends analytically with value \(\sqrt2\) independent of the parameters. This justifies the variational equations and their zero initial data, with no assertion of uniform analytic radius in \(\mu\) without an estimate.

Differentiating in \(a\) with \(\mu\) fixed gives
\[
(\partial_a u_\sigma)'=g_u\,\partial_a u_\sigma+\sigma\,4\mu a(1-t^2)^2.
\]
Since \(g_u(t,u)=-[1+2(1-t^2)/u^2]/t\le-1/t\), variation of constants from any positive time \(s\) has damping multiplier \(\le s/t\). The initial term vanishes as \(s\downarrow0\). The forcing is of strictly constant sign in \(0<t<1\), so \(G_a(a,\mu)>0\) for \(\mu,a>0\) where both shoots exist. The old amplitude proof identifies \(G=0\) with symmetric periodic half-orbits. Here one may use the independently known lower bound \(A>2\) of Liu–Zhuang (arXiv:2609.27305v2) or establish a positive bracket with \(a>\sqrt3\) directly. The upper bound supplies \(A<4047/2000\).

At the true root \(G(A(\mu),\mu)=0\), the implicit function theorem gives locally analytic \(A\) and
\[
 A'(\mu)=-G_\mu(A(\mu),\mu)/G_a(A(\mu),\mu).
\]
Let \(H(\mu)=G_\mu(A(\mu),\mu)\). Whenever \(H(\mu)=0\), the chain rule reduces to \(H'(\mu)=G_{\mu\mu}(A(\mu),\mu)\). Thus strictly negative and positive flanks, plus a strictly positive \(G_{\mu\mu}\) at **each potential stationary point in the transition band**, give a unique upward zero of \(H\). One proof takes the first point where \(H\) returns to zero after an initial crossing. It is approached from positive values on its left and cannot have a strictly positive derivative. This theorem is different from uniqueness of the maximum without flank monotonicity.

For an amplitude box on \(\mu\in J\), a strict bracket \(G(L(\mu),\mu)<0<G(U(\mu),\mu)\) places \(A\) inside the tube. A certificate about \(G_\mu,G_{\mu\mu}\) must cover the full tube or carry a proven width error relative to it. Numerical samples and intervals in which the proof only encloses a root at one parameter are discovery evidence.

