# A sharp congruence minorant for adjoint squares of positive matrix maps

For every positive complex-linear map $T:M_d(\mathbb C)\to M_d(\mathbb C)$ with $d\ge1$, write $G=T^*(I)$ for its Hilbert–Schmidt adjoint image of the identity. Then
$$
T^*T(X)\succeq \frac1d GXG\qquad(X\succeq0).
$$
The coefficient $1/d$ is sharp even for primitive, doubly stochastic, self-adjoint completely positive maps. For self-adjoint primitive $T$, its even powers have nondecreasing rank on positive semidefinite inputs. A family with two Hermitian Kraus operators has exponent $2d-2$ and can retain rank one for the first $d-1$ steps. The general quadratic primitivity bound in the frozen proposition remains open.

## Congruence bound

The Hilbert–Schmidt adjoint $T^*$ is positive by self-duality of the positive semidefinite cone under the trace pairing. Fix any vectors $v,w$. Let $E_1,\ldots,E_d$ be the one-dimensional orthogonal projections in an eigenbasis of $T(vv^*)$. Set
$$
P_j=T^*(E_j),\quad
a_j=v^*P_jv,\quad b_j=w^*P_jw,\quad z_j=w^*P_jv.
$$
Each $P_j\succeq0$ and $\sum_j P_j=G$. The positive semidefinite form of $P_j$ gives $|z_j|^2\le a_jb_j$. Hence
$$
|w^*Gv|^2=\left|\sum_j z_j\right|^2\le d\sum_j a_jb_j
=d\,\operatorname{tr}(T(vv^*)T(ww^*))
=d\,w^*T^*T(vv^*)w.
$$
Here $a_j=\operatorname{tr}(E_jT(vv^*))$ is the eigenvalue associated to $E_j$ and $b_j=\operatorname{tr}(E_jT(ww^*))$. The bound follows for rank-one inputs by arbitrary choice of $w$ and for all positive semidefinite inputs by decomposing $X$ into a sum of positive multiples of rank-one projections.

For sharpness, let $E$ be diagonal pinching and $D(X)=\operatorname{tr}(X)I/d$. The map $T=(1-\varepsilon)E+\varepsilon D$, for $0<\varepsilon<1$, has the stated properties and is strictly positive in one step. At $v=w=d^{-1/2}(1,\ldots,1)^\mathsf T$, we have $G=I$, $|v^*Gv|^2=1$ and $\operatorname{tr}(T(vv^*)^2)=1/d$.

If $T$ is primitive, then $T(X)\ne0$ for every nonzero positive semidefinite $X$. Thus $v^*Gv=\operatorname{tr}(T(vv^*))>0$ for $v\ne0$. When $T=T^*$, the bound gives
$$
\operatorname{ran}(GXG)\subseteq\operatorname{ran}(T^2(X)),\qquad
\operatorname{rank}(T^2(X))\ge\operatorname{rank}(X).
$$
The range inclusion follows by reversing the inclusion of kernels for ordered positive semidefinite matrices. Also, for $X\succ0$ with $\det X=1$, conjugating the inequality by $(GXG)^{-1/2}$ and multiplying eigenvalues gives $\det(T^2(X))\ge d^{-d}\det(G)^2$. This bounds the operator-scaling capacity of $T^2$ from below.

## Exact delay with two Hermitian Kraus operators

Let $d\ge2$, let $A$ be invertible and Hermitian, and let $b$ be cyclic for $A$, so $b,Ab,\ldots,A^{d-1}b$ form a basis. Set $B=bb^*$ and $T(X)=AXA+BXB$. This map is completely positive and self-adjoint in the Hilbert–Schmidt inner product. The support of $T^n(vv^*)$ is the span of $Kv$ over all length-$n$ words $K$ in $A,B$, since $T^n(vv^*)$ is the sum of their positive rank-one outer products. This uses the length-exact Kraus span formulation of Sanz et al.

For each $v\ne0$ there is a least $j\le d-1$ with $b^*A^jv\ne0$. For $n=2d-2$ and $0\le \ell\le n-j-1$, the word $A^\ell B^{n-j-\ell}A^j$ applied to $v$ gives a nonzero scalar multiple of $A^\ell b$. If $j\le d-2$, this includes a full basis. If $j=d-1$, these words span $W=\operatorname{span}(b,\ldots,A^{d-2}b)$. Now $v\perp W$ and the all-$A$ word gives $A^{2d-2}v\notin W$ because $v^*A^{2d-2}v=\|A^{d-1}v\|^2>0$. Thus $T^n$ is strictly positive on all nonzero rank-one inputs, hence on every nonzero positive semidefinite input.

For the lower bound choose $v\ne0$ in $W^\perp$. For $n=2d-3$, any nonzero word with at least one $B$ must have at least $d-1$ copies of $A$ to the right of its rightmost $B$. The number of copies of $A$ to the left of the leftmost $B$ is then at most $d-3$. All such outputs lie in the span of $b,\ldots,A^{d-3}b$, interpreted as zero for $d=2$. The all-$A$ word supplies at most one further dimension and the span is proper. Strict positivity of an iterate of a positive map persists at all later steps, so the exponent is exactly $2d-2$. With the same $v$, any word of length at most $d-1$ that contains $B$ vanishes on $v$. Consequently the iterates of $vv^*$ at times $0,\ldots,d-1$ have rank one. For a concrete example take $A=\operatorname{diag}(1,2,3)$, $b=(1,1,1)^\mathsf T$ and $v=(1,-2,1)^\mathsf T$. The determinants at times 2, 3 and 4 are respectively $0$, $0$ and $15347520$.

## Relation to the source and replay

Vats's Theorem 11.9 proves a $d-1$ bound for primitive normal unital positive maps. Remark 11.11 already gives the exponent $2d-2$ by a classical lift and shows that $\operatorname{ran}(X)$ need not be contained in $\operatorname{ran}(T^2(X))$ without unitality. The congruence above uses $G\operatorname{ran}(X)$ as the subspace that always survives. The two-Kraus construction gives the same exponent with a rank-one initial stall. Sanz et al. give the Kraus-word support method for completely positive channels. The abstract of Shitov's 2026 paper gives a bound on the first full length-exact matrix algebra span when such a span exists. The published full text was unavailable in this review. [Vats, Theorem 11.9 and Remarks 11.11 and 11.14](https://zenodo.org/records/24785156/files/positive_wielandt_monolith.pdf) · [Sanz et al., Proposition 1 and Lemma 2](https://arxiv.org/pdf/0909.5347) · [Shitov](https://doi.org/10.1007/s00023-026-01728-6)

The Lean file verifies the positive semidefinite decomposition inequality, including its matrix Cauchy–Schwarz step. It also verifies persistence of the frozen strict-positivity predicate and the three exact determinants. The adjoint and spectral reduction, optimality, capacity bound and general Kraus-word argument are the written proofs above.

Use a Lake project prepared with the target's pinned Mathlib cache, Lean 4.35.0 and the checked-in manifest. The script verifies its environment digests and the frozen target, compiles at trust zero with warnings as errors, and replays the two modules with leanchecker.

```sh
docs/research/adjoint-congruence/replay.sh lean/environment
```

Codex (GPT-6) developed and replayed the argument. Original contributions in this package are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
