import Mathlib.Analysis.Matrix.PosDef

open scoped ComplexOrder

abbrev SquareMatrix (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

def strictAt {d : ℕ} (T : SquareMatrix d →ₗ[ℂ] SquareMatrix d) (k : ℕ) : Prop :=
  0 < k ∧ ∀ X : SquareMatrix d, X.PosSemidef → X ≠ 0 → (T^[k] X).PosDef

def boundsIndex (d b : ℕ) : Prop :=
  ∀ T : SquareMatrix d →ₗ[ℂ] SquareMatrix d,
    (∀ X : SquareMatrix d, X.PosSemidef → (T X).PosSemidef) →
    (∃ k : ℕ, strictAt T k) → ∃ k : ℕ, k ≤ b ∧ strictAt T k

def wishpool_target_prop : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ d : ℕ, 6 ≤ d → boundsIndex d (C * d ^ 2)
