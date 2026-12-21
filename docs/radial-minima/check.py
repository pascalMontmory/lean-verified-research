"""Exact supporting calculations for the research note. Run with Python and SymPy."""
import sympy as sp


def check(lhs, rhs):
    difference = sp.factor(lhs - rhs)
    if difference != 0:
        raise ValueError(f"Nonzero difference: {difference}")


a, b, c, t, E, K, n, h = sp.symbols("a b c t E K n h", positive=True)
p = (b-a)/(c-a)
q = 1-p
slopes = (a, b, c)
X = []
for i, ai in enumerate(slopes):
    aj, ak = slopes[:i] + slopes[i+1:]
    X.append((K + aj*ak*E) / ((ai-aj)*(ai-ak)))
for order, target in enumerate((E, 0, K)):
    check(sum(x*(-u)**order for x, u in zip(X, slopes)), target)

# Ratios before taking the real powers q and p in (6).
check((-X[0]/(q*X[1])).subs(K, t*E), (t+b*c)/(t+a*c))
check((-X[2]/(p*X[1])).subs(K, t*E), (t+a*b)/(t+a*c))
check(q/(t+b*c) + p/(t+a*b) - 1/(t+a*c),
      -(b-a)*(c-b)*t/((t+b*c)*(t+a*b)*(t+a*c)))

r = (X[0]*X[2]/X[1]**2).subs(K, t*E)
spacing = {a: n*h, b: (n+1)*h, c: (n+2)*h}
check(r.subs(spacing), sp.Rational(1, 4)
      + (1-(t/(t+n*(n+2)*h**2))**2)/(4*n*(n+2)))
radial = sp.factor(r.subs(spacing).subs({n: 6, h: 3}))
check(radial, (49-(t/(t+432))**2)/192)
check(sp.limit(radial, t, 0), sp.Rational(49, 192))
check(sp.limit(radial, t, sp.oo), sp.Rational(1, 4))

s = sp.Symbol("s", real=True)
U = 6*sp.exp(-s) - 9*sp.exp(-2*s) + 4*sp.exp(-3*s)
for point, values in [(0, (1, 0, 6)), (sp.log(2), (sp.Rational(5, 4), 0, -sp.Rational(3, 2)))]:
    for order, value in enumerate(values):
        check(U.diff(s, order).subs(s, point), value)
print(f"SymPy {sp.__version__}: all symbolic checks passed.")
