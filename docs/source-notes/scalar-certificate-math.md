# Exact enclosures for the normalized scalar shoots

The two positive functions \(u_\sigma\) are defined in [shooting-to-orbit.md](shooting-to-orbit.md). Use \(a=4047/2000\) and \(B(t)=a^2(1-t^2)^2-1\).

## The defect estimate

Let \(p\) be a positive, continuous piecewise cubic on \(0\le t\le1\). Its defect on a time cell is
\[
D=tpp'+p^2-2(1-t^2)-\sigma\,2\mu B(t)t p.
\]
Setting \(e=u_\sigma-p\) and subtracting the two equations gives
\[
e'=-\frac{1+2(1-t^2)/(u_\sigma p)}{t}e-\frac{D}{t p}.
\]
It follows that \((t|e|)'\le |D|/p\) almost everywhere. Equivalently, the linear equation for \(W=t e\) has nonnegative damping, and an affine envelope with slope \(\sup |D|/p\) bounds its absolute value on the cell. At \(t=0\) the weighted initial error is zero because the ratio \(u_\sigma\) is finite. At each seam \(W\) is continuous. Thus the sum of cell widths times \(\sup |D|/p\) bounds the terminal error. The actual proof uses the positivity of the polynomial denominator and exact bounds on scale-normalized Bernstein coefficients.

## Enclosing a continuous parameter cell

The divided equation \(u'=g(t,u,\mu)\) has
\[
g(t,u,\mu)=\frac{2(1-t^2)/u-u}{t}+\sigma 2\mu B(t).
\]
This is decreasing and convex in positive \(u\) and affine in \(\mu\). Let \(\mu=(1-\lambda)\mu_0+\lambda\mu_1\) and \(Q=(1-\lambda)U_0+\lambda U_1\) for the true endpoint shoots of one sign. Then
\[
Q'-g(t,Q,\mu)=\frac{2(1-t^2)}{t}
 \frac{\lambda(1-\lambda)(U_1-U_0)^2}{U_0U_1Q}\ge0.
\]
Apply the weighted difference equation to \(Q-u\). Its forcing is nonnegative, so \(Q\ge u\), including the endpoint \(t=1\). If both \(U_i\ge c>0\), a quantitative upper bound on \(Q(1)-u(1)\) follows by integrating \(t\) times the displayed excess. For this, the parameter difference equation with forcing \(2\sigma B(\mu_1-\mu_0)\) yields
\[
|U_1(t)-U_0(t)|\le (a^2-1)t(\mu_1-\mu_0).
\]
Use \(\int_0^1(1-t^2)t^2dt=2/15\) to obtain
\[
Q(1)-u(1;\mu)\le
\frac{4(a^2-1)^2(\mu_1-\mu_0)^2}{15c^3}\lambda(1-\lambda).
\]

For the minus shoot only \(u_-\le Q_-\) is needed. For the plus shoot, \(c=2/5\) suffices uniformly. On \(x\ge1\), the speed-squared inequality gives \(u_+\ge\sqrt{2-t^2}\ge1\). For \(x\le1\), the two direct estimates are
\[
V_+(x)\ge\mu f(a),\qquad V_+(x)\ge\sqrt{a^2-1}-(2/3)\mu.
\]
For \(\mu\ge5/4\) the first is greater than \(5/6\). For \(\mu\le5/4\) the second is greater than \(11/12\). Divide by \(at\le a\). The sharper valid constant \(\max(2/5,\min(1,\mu_0 f(a)/a))\) is used by the checker. Subtract the quantitative plus error, with \(\lambda(1-\lambda)\le1/4\), from the smaller certified gap at the two endpoints of each parameter cell.

## Extending to \(0<\mu\le h\)

At \(\mu=0\) the two true shoots coincide and \(u_\sigma(t;0)=\sqrt{2-t^2}\ge1\). For the first certified parameter \(h=1/128\), the parameter difference bound gives \(u_+(t;h)\ge c_0=1-(a^2-1)h>0\). Keep \(\lambda(1-\lambda)\) in the interpolation estimate, where \(\mu=\lambda h\). The gap is at least
\[
\lambda\,g_h-\lambda(1-\lambda)\frac{4(a^2-1)^2h^2}{15c_0^3}
\]
with \(g_h\) the rigorously checked endpoint gap at \(h\). The finite checker proves that \(g_h\) strictly exceeds the coefficient of \(\lambda(1-\lambda)\). The displayed lower bound is therefore positive for every \(0<\lambda\le1\).

