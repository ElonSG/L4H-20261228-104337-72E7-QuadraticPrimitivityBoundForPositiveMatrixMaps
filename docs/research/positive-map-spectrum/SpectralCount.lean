import Mathlib

namespace PositiveMapRange

theorem top_of_stalled_blocks (rank : ℕ → ℕ) (d L : ℕ)
    (hd : 1 ≤ rank 0) (hbound : ∀ j, rank j ≤ d) (hmono : Monotone rank)
    (hstep : ∀ j, rank j < d → rank j < rank (j + L)) :
    rank ((d - 1) * L) = d := by
  suffices ∀ j, j < d → j+1 ≤ rank (j*L) by
    have hdp : 0 < d := hd.trans (hbound 0)
    exact le_antisymm (hbound _) (by have := this (d-1) (by omega); omega)
  intro j
  induction j with
  | zero => intro _; simpa using hd
  | succ j ih =>
    intro hj
    rw [Nat.succ_mul]
    have hj' := ih (by omega)
    by_cases hs : rank (j * L) < d
    · have := hstep (j*L) hs
      omega
    · have hm := hmono (Nat.le_add_right (j*L) L)
      omega

/-- Group equal exponential bases before applying the Vandermonde theorem.
    The conclusion is stated for integer nonnegative times. -/
theorem exponential_identity {L : ℕ} (b a : Fin L → ℝ)
    (hb : Function.Injective b)
    (h : ∀ t : ℕ, t < L → (∑ i, a i * b i ^ t) = 0) :
    ∀ t : ℕ, (∑ i, a i * b i ^ t) = 0 := by
  have ha : a = 0 :=
    Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hb (fun i => h i i.isLt)
  simp [ha]

/-- There are at most this many bases of the form pair-product divided by
    pair-product. The input set has already merged equal products. -/
theorem ratio_card (S : Finset ℝ) :
    ((S ×ˢ S).image (fun r => r.1/r.2)).card ≤ S.card^2 := by
  classical
  calc
    _ ≤ (S ×ˢ S).card := Finset.card_image_le
    _ = S.card^2 := by rw [Finset.card_product,pow_two]

#print axioms PositiveMapRange.top_of_stalled_blocks
#print axioms PositiveMapRange.exponential_identity
#print axioms PositiveMapRange.ratio_card


open Polynomial

/-- Nonnegativity on the positive ray makes every positive root at least double. -/
theorem positive_zeros (p : ℝ[X]) (hp : ∀ x : ℝ, 0 < x → 0 ≤ p.eval x)
    (S : Finset ℝ) (hz : ∀ x ∈ S, 0 < x ∧ p.eval x = 0)
    (hc : p.natDegree < 2*S.card) : p = 0 := by
  classical
  by_contra hne
  have hroot : S ⊆ p.roots.toFinset := by
    intro x hx
    exact Multiset.mem_toFinset.mpr ((mem_roots hne).mpr (hz x hx).2)
  have hdouble : ∀ x ∈ S, 2 ≤ p.roots.count x := by
    intro x hx
    obtain ⟨hxpos, hzero⟩ := hz x hx
    have hmin : IsLocalMin (fun y => p.eval y) x := by
      filter_upwards [eventually_gt_nhds hxpos] with y h
      exact hzero.trans_le (hp y h)
    have hd := hmin.deriv_eq_zero
    rw [p.deriv] at hd
    obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr (show p.IsRoot x from hzero)
    rw [hq, derivative_mul] at hd
    simp at hd
    rw [count_roots, le_rootMultiplicity_iff hne, hq, pow_two]
    exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr hd)
  have hcard : 2*S.card ≤ p.natDegree := by
    calc
      _ = ∑ _x ∈ S, (2:ℕ) := by simp [mul_comm]
      _ ≤ ∑ x ∈ S, p.roots.count x := Finset.sum_le_sum hdouble
      _ ≤ ∑ x ∈ p.roots.toFinset, p.roots.count x :=
        Finset.sum_le_sum_of_subset_of_nonneg hroot (fun _ _ _ => Nat.zero_le _)
      _ ≤ p.natDegree := by rw [Multiset.toFinset_sum_count_eq]; exact p.card_roots'
  omega

theorem geometric_zeros (p : ℝ[X]) (D : ℕ) (r : ℝ) (hr : 1 < r)
    (hp : ∀ x : ℝ, 0 < x → 0 ≤ p.eval x)
    (hd : p.natDegree ≤ 4*D)
    (hz : ∀ j : ℕ, j < 2*D+1 → p.eval (r^j) = 0) : p = 0 := by
  classical
  let S := (Finset.range (2*D+1)).image (fun j => r^j)
  apply positive_zeros p hp S
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨pow_pos (by linarith) _, hz j (Finset.mem_range.mp hj)⟩
  · have hcard : S.card = 2*D+1 := by
      unfold S
      rw [Finset.card_image_of_injective _ (pow_right_strictMono₀ hr).injective, Finset.card_range]
    omega

#print axioms PositiveMapRange.geometric_zeros

end PositiveMapRange
