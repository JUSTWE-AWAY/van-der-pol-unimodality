# Candidate analytic upper bound for all μ ≥ 16

Let a=4047/2000, f(x)=x³/3−x, and let V_−, V_+ be the positive speeds of the forward and reflected backward shoots from the same amplitude a on 0<x<a. As functions of s=a−x they solve dV_σ/ds=x/V_σ+σ μ(x²−1), with V_σ(0)=0. See scalar-shooting.md for the implication of the strict comparison at x=0.

For the plus shoot, integrating from s=0 gives V_+(x)≥μ(f(a)−f(x)). This is positive for 0≤x<a: f(a)>0, f≤0 on [0,1], and f strictly increases on [1,a]. The integral of x/V near the initial turning point is finite by the elementary square-root asymptotic. In particular the plus shoot reaches x=0 transversely, with V_+(0)≥μ f(a).

For the minus shoot, let c=9/8 and k=9/34. For x≥c, the decreasing function x/(x²−1) is at most c/(c²−1)=72/17, hence x/[μ(x²−1)]≤k when μ≥16. The constant bound V_−≤k persists on [c,a] by scalar comparison with dV_−/ds≤0 at V_−=k. On [1,c] we have d(V_−²)/ds=2x−2μ(x²−1)V_−≤2x. Therefore V_−(1)²≤k²+c²−1.

For x in [0,1], put I(x)=2/3−x+x³/3 and E(x)=V_−(x)−μ I(x). Up to changing parameter from x to s, dE/ds=x/V_−≥0, so E≥V_−(1)>0, and d(E²)/ds≤2x. With b=3/5 the exact inequality k²+c²−b²<1 gives E(b)<1. On [0,b], V_−≥μ I(b) and hence E(0)≤E(b)+b²/(2μ I(b))<1+135/1664=1799/1664. Thus V_−(0)<(2/3)μ+1799/1664.

Since f(a)−2/3>3(a−2)=141/2000 and 16(141/2000)>1799/1664, we get V_+(0)>V_−(0) for every μ≥16. This is a uniform analytic comparison. The proof of the general shooting-to-orbit bridge and independent review are tracked separately.

