module

public import Spread.ATGBound

/-! A product of shared indices, flattened along any cut, consists of
identity blocks and zero padding up to row/column permutations. The
maps below index the nonzero part without assuming a particular order. -/
@[expose] public section
noncomputable section
namespace Spread.ATG
open Matrix Finset Real
variable {I J K A D : Type} [Fintype I] [Fintype J] [Fintype K] [DecidableEq K]
  [Fintype A] [Fintype D]

/-- Average over copies of the same identity block. The total
Frobenius error may also have contributions on the padded rows. -/
theorem blocks [Nonempty A] [Nonempty D] (Y : Matrix I J ℝ)
    (r : A × K → I) (c : D × K → J)
    (hr : Function.Injective r) (hc : Function.Injective c)
    (hid : ∀ a d i j, Y (r (a,i)) (c (d,j)) = if i=j then 1 else 0)
    (b : ℕ) {q : ℕ} (hq : 1 ≤ q) (Z G : Matrix I J ℤ)
    {ε : ℝ} (he : 0 ≤ ε) (h1 : ε < 1)
    (herr : energy (Y - approx b q Z G) ≤
      Fintype.card A * (Fintype.card D * (ε^2 * Fintype.card K))) :
    ((q:ℝ)*log 2 - log (1+ε)) * ((1-ε^2)*Fintype.card K) ≤
      price b q * (cast Z).rank := by
  let R (a : A) (i : K) := r (a,i)
  let C (d : D) (j : K) := c (d,j)
  let E := Y - approx b q Z G
  have tot : (∑ a, ∑ d, energy (E.submatrix (R a) (C d))) ≤
      Fintype.card A * (Fintype.card D * (ε^2 * Fintype.card K)) := by
    refine le_trans ?_ ((energy_sub E hr hc).trans herr)
    simp only [energy,Fintype.sum_prod_type,submatrix_apply,R,C]
    rw [sum_comm]
    exact le_of_eq (sum_congr rfl fun _ _ => sum_comm)
  obtain ⟨a,d,small⟩ : ∃ a d, energy (E.submatrix (R a) (C d)) ≤ ε^2 * Fintype.card K := by
    by_contra! hn
    apply tot.not_gt
    have w : (∑ _a : A, ∑ _d : D, ε^2 * Fintype.card K) =
        Fintype.card A * (Fintype.card D * (ε^2 * Fintype.card K)) := by
      rw [sum_const,card_univ,nsmul_eq_mul,sum_const,card_univ,nsmul_eq_mul]
    rw [←w]
    exact sum_lt_sum_of_nonempty univ_nonempty fun a _ =>
      sum_lt_sum_of_nonempty univ_nonempty fun d _ => hn a d
  have w : Y.submatrix (R a) (C d) = 1 := by
    ext i j
    simp only [R,C,submatrix_apply,hid,Matrix.one_apply]
  change energy (Y.submatrix (R a) (C d) - (approx b q Z G).submatrix (R a) (C d)) ≤ _ at small
  rw [w,approx_select] at small
  have low := identity_bound b hq (Z.submatrix (R a) (C d)) (G.submatrix (R a) (C d)) he h1 small
  apply le_trans low
  exact mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (rank_submatrix_le (cast Z) (R a) (C d))) (price_pos b hq).le

end Spread.ATG
