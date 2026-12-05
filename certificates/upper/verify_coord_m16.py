"""Independent exact arithmetic check of the coordination M=16 comparison."""
from fractions import Fraction as Q

a,c,k,b=Q(4047,2000),Q(9,8),Q(9,34),Q(3,5)
f=lambda x:x**3/3-x
I=lambda x:f(x)+Q(2,3)
assert c/(c*c-1)/16==k
assert I(b)==Q(52,375)
assert k*k+c*c-b*b<1
assert b*b/(2*16*I(b))==Q(135,1664)
assert f(a)-Q(2,3)>3*(a-2)==Q(141,2000)
assert 16*Q(141,2000)>Q(1799,1664)
print('fold/post-fold squared margin:',1-k*k-c*c+b*b)
print('positive endpoint comparison margin:',16*Q(141,2000)-Q(1799,1664))
print('PASS: all rational inequalities of coordination M=16 proof.')
