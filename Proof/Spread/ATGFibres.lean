module

public import Spread.ATGBound

/-! A robust rank bound for deterministic maps with unequal fibre sizes.
A cover t assigns a fraction between zero and one to each output symbol.
Summing it along the input map measures the fraction of mass retained. -/
@[expose] public section
noncomputable section
namespace Spread.ATG
open Matrix Finset
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]

def incidence (π : J → I) : Matrix I J ℝ := Matrix.of fun i j => if i=π j then 1 else 0
def err (π : J → I) (B : Matrix I J ℝ) (j : J) :=
  ∑ i, (incidence π i j - B i j)^2

theorem incidence_energy (π : J → I) : energy (incidence π) = Fintype.card J := by
  simp [energy,incidence]

omit [Fintype J] in
theorem err_nonneg (π : J → I) (B : Matrix I J ℝ) (j : J) : 0 ≤ err π B j :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma best_column (π : J → I) (B : Matrix I J ℝ) (i : I) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (∀ j, π j=i → 1-err π B j ≤ t) ∧
      (0 < t → ∃ j, π j=i ∧ err π B j=1-t) := by
  by_cases w : ∃ j, π j=i
  · obtain ⟨j,hj⟩ := w
    obtain ⟨x,hx,e⟩ := exists_min_image (univ.filter fun j => π j=i) (err π B)
      ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
    refine ⟨max 0 (1-err π B x),le_max_left _ _,max_le zero_le_one
      (sub_le_self _ (err_nonneg _ _ _)),?_,?_⟩
    · exact fun y hy => le_trans (sub_le_sub_left (e y (mem_filter.mpr ⟨mem_univ _,hy⟩)) _)
        (le_max_right _ _)
    intro a
    refine ⟨x,(mem_filter.mp hx).2,?_⟩
    rw [max_eq_right (by exact le_of_lt (lt_of_not_ge fun h => a.not_ge (max_le le_rfl h)))]
    ring
  exact ⟨0,le_rfl,zero_le_one,fun j h => (w ⟨j,h⟩).elim,fun a => (lt_irrefl _ a).elim⟩

omit [Fintype J] in
lemma restricted_loss (π : J → I) (B : Matrix I J ℝ) (t : I → ℝ) (m : ∀ i, 0 ≤ t i)
    (c : {i // 0 < t i} → J)
    (f : ∀ i, π (c i) = i.val) (g : ∀ i, err π B (c i) = 1-t i.val) :
    ∑ i, t i ≤ saving (B.submatrix Subtype.val c) := by
  classical
  let S := {i // 0 < t i}
  have u : ∑ i : S, t i.val = ∑ i, t i := by
    have a := Fintype.sum_subtype_add_sum_subtype (fun i => 0<t i) t
    have z : ∑ i : {i // ¬0<t i}, t i.val = 0 :=
      sum_eq_zero fun i _ => (le_of_not_gt i.property).antisymm (m _)
    rwa [z,add_zero] at a
  rw [saving_eq,←u,le_sub_comm]
  have e : (Fintype.card S:ℝ) - ∑ i : S, t i.val = ∑ i : S, err π B (c i) := by
    simp only [g,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one]
  rw [e]
  refine sum_le_sum fun j _ => ?_
  have a (i : S) : (1-B.submatrix Subtype.val c) i j =
     incidence π i.val (c j) - B i.val (c j) := by
    simp only [incidence,Matrix.of_apply,Matrix.sub_apply,Matrix.submatrix_apply,Matrix.one_apply,
      f,Subtype.val_inj]
  simp only [a]
  exact sum_inj_le (Subtype.val_injective (p:=fun i => 0<t i))
    (fun i => (incidence π i (c j) - B i (c j))^2) (fun _ => sq_nonneg _)

/-- The approximation is Z/2^b and the divisible error is 2^q G.
The coverage is lower bounded even when some outputs have no preimage. -/
theorem fractional (π : J → I) (b : ℕ) {q : ℕ} (hq : 1 ≤ q) (Z G : Matrix I J ℤ) :
    ∃ t : I → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ 1) ∧
      (Fintype.card J:ℝ) - energy (incidence π - approx b q Z G) ≤ ∑ j, t (π j) ∧
      floorCost q * (∑ i, t i) ≤ price b q * (cast Z).rank := by
  let B := approx b q Z G
  choose t ht hu he h using best_column π B
  refine ⟨t,fun i => ⟨ht i, hu i⟩,?_,?_⟩
  · have y := sum_le_sum (s:=univ) (fun j _ => he (π j) j rfl)
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at y
    exact y
  let S := {i // 0 < t i}
  choose c hc p using (fun i : S => h i.val i.property)
  have low := restricted_loss π B t ht c hc p
  apply le_trans (mul_le_mul_of_nonneg_left low (floorCost_pos hq).le)
  apply le_trans (uniform b hq (Z.submatrix Subtype.val c) (G.submatrix Subtype.val c))
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (rank_submatrix_le (cast Z)
    Subtype.val c)) (price_pos b hq).le

end Spread.ATG
