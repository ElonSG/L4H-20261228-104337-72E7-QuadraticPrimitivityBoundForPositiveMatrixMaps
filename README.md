# Quadratic bound on the primitivity index of positive maps on complex matrices

## Original statement

Is there a positive integer $C$ such that, for every integer $d\ge 6$, every primitive positive complex linear map on $M_d(\mathbb C)$ has primitivity index at most $C d^2$?

## Source or original work

Jagrit Vats attributes the general question to Guillaume Aubrun. In the first open problem of Section 12.2, Vats asks for a quadratic bound, the stronger growth estimate in parentheses.

## Definitions and assumptions

Write $M_d(\mathbb C)$ for the complex $d$ by $d$ matrices. A complex linear endomorphism $T$ is positive if it sends every positive semidefinite matrix to a positive semidefinite matrix. It is primitive if some integer $k\ge 1$ makes the iterate $T^k(X)$ positive definite for every nonzero positive semidefinite $X$. The primitivity index is the least such $k$. No further conditions on $T$ are imposed.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Section 12.2, item one, polynomial and quadratic bounds on the maximal exponent

https://zenodo.org/records/24785156/files/positive_wielandt_monolith.pdf

Paper 6b323a2005bc58848664f177 / 3 / growth

SHA-256: 8c73db44f927c182089db57c6cd28539ffd9e654424f1a75fce68ab8fdeed695

Section 12.2, item (1), page 59, final sentence, quadratic bound in parentheses

Does there exist a polynomial (or $O(d^2)$) bound on $\gamma(\mathcal{M}_d^+)$ for all $d \ge 6$?
