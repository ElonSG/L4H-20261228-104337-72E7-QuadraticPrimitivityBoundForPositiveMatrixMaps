# Spectral bounds on the length of constant-rank blocks

Let $T$ be a primitive positive complex-linear map on $d$-by-$d$ complex matrices, with $d\ge2$. Let $q(T)$ be the least positive power taking every nonzero positive semidefinite input to a positive definite matrix. Suppose for some $m\ge1$, $c>0$ and positive definite $G$ that
$$
\Psi(X):=T^m(X)\succeq cGXG\qquad (X\succeq0).
$$
Write $E$ for the set of distinct eigenvalues of $G$, $P=\{ab:a,b\in E\}$ and $R=\{u/v:u,v\in P\}$. Then
$$
q(T)\le m(d-1)|R|\le m(d-1)|P|^2.
$$
In particular $|P|\le |E|(|E|+1)/2$. If there are $a>0$, $r>1$ and an integer $D\ge0$ such that $E\subseteq\{ar^j:0\le j\le D\}$, the sharper bound is
$$
q(T)\le m(d-1)(2D+1).
$$
This gives a quadratic estimate when $m$ is bounded and the spectral span $D$ is at most a constant times $d$. It permits many distinct eigenvalues and gaps in the progression.

## Proof

The minorant gives $G\operatorname{ran}X\subseteq\operatorname{ran}\Psi(X)$ by kernel inclusion. In particular the ranks of the iterates of any nonzero positive semidefinite input are nondecreasing. Suppose $L$ successive steps leave a rank below $d$ unchanged. Denote the initial range of this block by $V$. The ranges are then exactly $G^jV$ for $0\le j\le L$.

For any $x\in V$ and $y\perp V$, consider
$$
f(t)=(G^{-t-1}y)^*\Psi(G^t xx^*G^t)(G^{-t-1}y).
$$
This is nonnegative on the real line. For $0\le j<L$, the rank-one matrix $G^jxx^*G^j$ is dominated by a nonnegative multiple of the positive semidefinite iterate with range $G^jV$. Indeed that iterate is positive definite on its range and the rank-one matrix is supported there. Positivity of $\Psi$ implies that the image of the rank-one matrix has range in $G^{j+1}V$. The vector $G^{-j-1}y$ is perpendicular to that range, giving $f(j)=0$.

Diagonalize $G$ with orthogonal spectral projections. The two input factors each contribute an eigenvalue to the power $t$. The two testing factors contribute inverse eigenvalues to the power $t$ and a constant inverse factor each. Expanding by linearity therefore gives
$$
f(t)=\sum_{b\in R} A_b b^t .
$$
Equal bases are grouped. Since the value is real, one may replace each coefficient by its real part. For $L=|R|$ the equations at consecutive integers form a transposed Vandermonde system with distinct positive bases, so all coefficients vanish.

For the geometric spectrum, the common scale cancels from the ratios. Put $z=r^t$. The exponents of $z$ lie between $-2D$ and $2D$. Hence $z^{2D} f(t)$ is a polynomial in $z$ of degree at most $4D$, nonnegative on the positive ray. At each positive root its derivative vanishes by the local minimum condition. With $L=2D+1$ there are $2D+1$ distinct positive roots, counting at least twice each. This exceeds the degree, so the polynomial vanishes identically.

In either case $f(j)=0$ for all integers $j\ge0$. For any fixed $j$ and $x$, the testing vectors span $(G^{j+1}V)^\perp$ as $y$ ranges through $V^\perp$. A positive semidefinite matrix kills every vector on which its quadratic form is zero. Thus $\Psi$ maps every positive semidefinite input supported on $G^jV$ into the next range $G^{j+1}V$, by decomposing that input into rank-one terms. This traps all future iterates in proper subspaces. Primitivity rules it out. Indeed $T$ cannot kill a nonzero positive input, and $T(I)$ must have full rank since otherwise all outputs on positive inputs would have range in the same proper subspace. Thus once a positive definite output occurs, every later iterate is positive definite.

Every $L$ steps below full rank must consequently increase rank by at least one. Starting at rank at least one, $(d-1)L$ steps of $\Psi$ suffice, giving the asserted bound.

## Application and verification

For Hilbert–Schmidt self-adjoint primitive $T$, the [adjoint-square inequality](https://github.com/ElonSG/L4H-20261228-104337-72E7-QuadraticPrimitivityBoundForPositiveMatrixMaps/blob/a8da9f46d5c4a95fa84c456f41d834657eb39db6/docs/research/adjoint-congruence/README.md) supplies the hypothesis with $m=2$, $G=T(I)$ and $c=1/d$. As an example, a spectrum contained in $\{1,2,4,8\}$ gives $D=3$ and $q(T)\le14(d-1)$, even when all four values appear. The two-value case can always be written with $D=1$, giving the earlier estimate.

The argument extends [loning's two-eigenvalue proof](https://github.com/lean4human/L4H-20261228-104337-72E7-QuadraticPrimitivityBoundForPositiveMatrixMaps/issues/2#issuecomment-8290055477). The geometric polynomial and the general ratio count are the new steps. [SpectralCount.lean](SpectralCount.lean) checks the Vandermonde implication, ratio cardinality bound, positive-root argument, geometric specialization and final rank count. The operator argument is written above. The full [frozen problem](https://github.com/lean4human/L4H-20261228-104337-72E7-QuadraticPrimitivityBoundForPositiveMatrixMaps/blob/93d0380ce50178b967ceff8804980566daa2168d/lean/targets/proposition/Target.lean) remains open.

Use Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679, with the current directory and built Mathlib dependencies on the Lean path.

```sh
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -j2 --trust=0 -DwarningAsError=true -o SpectralCount.olean SpectralCount.lean
leanchecker SpectralCount
```

Codex GPT-6 developed and checked this extension. Original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
