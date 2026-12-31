-- SPDX-License-Identifier: CC-BY-4.0
import PositiveTarget
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace AdjointCongruence

open scoped BigOperators ComplexOrder
open Matrix

theorem sum_square_bound {d : ℕ} (z : Fin d → ℂ) (q : Fin d → ℝ)
    (hq : ∀ j, ‖z j‖ ^ 2 ≤ q j) :
    ‖∑ j, z j‖ ^ 2 ≤ (d : ℝ) * ∑ j, q j := by
  have hnorm := norm_sum_le (s := Finset.univ) (f := z)
  have hz : ‖∑ j, z j‖ ^ 2 ≤ (∑ j, ‖z j‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hc := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d))) (f := fun j => ‖z j‖)
  simp only [Finset.card_univ, Fintype.card_fin] at hc
  exact hz.trans (hc.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hq j)
    (Nat.cast_nonneg _)))

/-- Scalar consequence of a basis decomposition of the two adjoint images. -/
theorem coefficient_bound {d : ℕ} (hd : 0 < d) (z : Fin d → ℂ)
    (p : Fin d → ℝ) (q : Fin d → ℝ)
    (hCS : ∀ j, ‖z j‖ ^ 2 ≤ p j * q j) :
    (1 / (d : ℝ)) * ‖∑ j, z j‖ ^ 2 ≤ ∑ j, p j * q j := by
  have hpos : (0 : ℝ) < d := by exact_mod_cast hd
  rw [one_div_mul_eq_div,_root_.div_le_iff₀ hpos]
  simpa only [mul_comm] using sum_square_bound z (fun j => p j * q j) hCS

/-- Cauchy–Schwarz for the possibly degenerate form induced by a positive matrix. -/
theorem psd_cauchy_schwarz {d : ℕ} (P : SquareMatrix d) (hP : P.PosSemidef)
    (v w : Fin d → ℂ) :
    ‖star w ⬝ᵥ (P *ᵥ v)‖ ^ 2 ≤
      (star v ⬝ᵥ (P *ᵥ v)).re * (star w ⬝ᵥ (P *ᵥ w)).re := by
  let := P.toSeminormedAddCommGroup hP
  let := P.toInnerProductSpace hP
  have hnorm := norm_inner_le_norm (𝕜 := ℂ) w v
  have hs := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [mul_pow, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) w,
    InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) v] at hs
  change ‖(P *ᵥ v) ⬝ᵥ star w‖ ^ 2 ≤
    ((P *ᵥ w) ⬝ᵥ star w).re * ((P *ᵥ v) ⬝ᵥ star v).re at hs
  simpa only [dotProduct_comm _ (star w), dotProduct_comm _ (star v),
    mul_comm ((star w ⬝ᵥ (P *ᵥ w)).re)] using hs

/-- A positive matrix decomposition controls the mixed entry of its sum. -/
theorem psd_decomposition_bound {d : ℕ} (hd : 0 < d) (P : Fin d → SquareMatrix d)
    (hP : ∀ j, (P j).PosSemidef) (v w : Fin d → ℂ) :
    (1 / (d : ℝ)) * ‖star w ⬝ᵥ ((∑ j, P j) *ᵥ v)‖ ^ 2 ≤
      ∑ j, (star v ⬝ᵥ (P j *ᵥ v)).re * (star w ⬝ᵥ (P j *ᵥ w)).re := by
  rw [sum_mulVec, dotProduct_sum]
  exact coefficient_bound hd _ _ _ (fun j => psd_cauchy_schwarz (P j) (hP j) v w)

/-- Persistent positivity after applying an arbitrary iterate of a primitive map. -/
theorem strict_iterate_persists {d k : ℕ} (T : SquareMatrix d →ₗ[ℂ] SquareMatrix d)
    (hpos : ∀ X : SquareMatrix d, X.PosSemidef → (T X).PosSemidef)
    (hk : strictAt T k) (r : ℕ) :
    strictAt T (k+r) := by
  have hzero (s : ℕ) : (T^[s]) 0 = 0 := by
    induction s with
    | zero => rfl
    | succ t ht => rw [Function.iterate_succ_apply', ht, map_zero]
  have hnonzero : ∀ X : SquareMatrix d, X.PosSemidef → X ≠ 0 → T X ≠ 0 := by
    intro X hp hn h
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk.1)
    have hbad := hk.2 X hp hn
    rw [Function.iterate_succ_apply, h, hzero] at hbad
    have hd : 0 < d := by
      by_contra h
      have d_zero : d = 0 := by omega
      subst d
      exact hn (Subsingleton.elim _ _)
    have i : Fin d := ⟨0, hd⟩
    have hstrict := hbad.diag_pos (i := i)
    simp at hstrict
  have hiter : ∀ n : ℕ, ∀ X : SquareMatrix d, X.PosSemidef → X ≠ 0 →
      (T^[n] X).PosSemidef ∧ T^[n] X ≠ 0 := by
    intro n X hp hn
    induction n with
    | zero => exact ⟨hp,hn⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨hpos _ ih.1, hnonzero _ ih.1 ih.2⟩
  refine ⟨Nat.add_pos_left hk.1 _, ?_⟩
  intro X hp hn
  rw [Function.iterate_add_apply]
  exact hk.2 _ (hiter r X hp hn).1 (hiter r X hp hn).2

private def exampleA : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; 0, 2, 0; 0, 0, 3]
private def exampleB : Matrix (Fin 3) (Fin 3) ℤ := !![1, 1, 1; 1, 1, 1; 1, 1, 1]
private def exampleX : Matrix (Fin 3) (Fin 3) ℤ := !![1, -2, 1; -2, 4, -2; 1, -2, 1]
private def exampleT (X : Matrix (Fin 3) (Fin 3) ℤ) :=
  exampleA * X * exampleA + exampleB * X * exampleB

/-- Integral Gram determinants for a rank-one input at three successive steps. -/
theorem example_determinants :
    ((exampleT^[2]) exampleX).det = 0 ∧
    ((exampleT^[3]) exampleX).det = 0 ∧
    ((exampleT^[4]) exampleX).det = 15347520 := by
  norm_num [Matrix.det_fin_three, Matrix.mul_apply, Fin.sum_univ_three,
    Function.iterate_succ_apply', exampleT, exampleA, exampleB, exampleX]

#print axioms coefficient_bound
#print axioms psd_cauchy_schwarz
#print axioms psd_decomposition_bound
#print axioms strict_iterate_persists
#print axioms example_determinants

end AdjointCongruence
