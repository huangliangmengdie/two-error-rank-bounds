module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Tactic.Linarith

/-! Rectangular minor extraction and two trace estimates for real matrices.
All ranks in this development are ordinary real matrix ranks. -/
@[expose] public section
noncomputable section
namespace Spread.ATG
open Matrix Finset Module
open scoped Matrix
variable {I J : Type} [Fintype I] [Fintype J]

omit [Fintype I] in
theorem columns (A : Matrix I J ℝ) {m : ℕ} (hm : A.rank=m) :
    ∃ c : Fin m → J, Function.Injective c ∧
       Submodule.span ℝ (Set.range (A.col ∘ c)) = Submodule.span ℝ (Set.range A.col) := by
  obtain ⟨T,f,hf,h,e⟩ := exists_linearIndependent' ℝ A.col
  let _ := Fintype.ofInjective f hf
  have r : Fintype.card T = m := by
    rw [←hm,rank_eq_finrank_span_cols,←h,finrank_span_eq_card e]
  let u := (Fintype.equivFinOfCardEq r).symm
  refine ⟨f ∘ u, hf.comp u.injective,?_⟩
  change Submodule.span ℝ (Set.range ((A.col ∘ f) ∘ u)) = _
  rw [u.surjective.range_comp,h]

theorem full_rank [DecidableEq I] {A : Matrix I I ℝ} (h : A.rank = Fintype.card I) :
    IsUnit A.det := by
  rw [←isUnit_iff_isUnit_det,←mulVec_surjective_iff_isUnit,mulVec_surjective_iff_rank_eq_card]
  exact h

theorem minor (A : Matrix I J ℝ) :
    ∃ r : Fin A.rank → I, ∃ c : Fin A.rank → J,
      Function.Injective r ∧ Function.Injective c ∧ (A.submatrix r c).det ≠ 0 := by
  obtain ⟨c,hc,e⟩ := columns A (m:=A.rank) rfl
  let C := A.submatrix id c
  have ec : C.rank = A.rank := by
    exact (rank_eq_finrank_span_cols C).trans ((congrArg (fun S : Submodule ℝ (I → ℝ) => finrank ℝ S) e).trans (rank_eq_finrank_span_cols A).symm)
  obtain ⟨r,hr,f⟩ := columns Cᵀ (m:=A.rank) (by rw [rank_transpose,ec])
  refine ⟨r,c,hr,hc,?_⟩
  apply IsUnit.ne_zero
  apply full_rank
  rw [Fintype.card_fin]
  refine Eq.trans ?_ ec
  rw [rank_eq_finrank_span_row,rank_eq_finrank_span_row C]
  exact congrArg (fun S : Submodule ℝ (Fin A.rank → ℝ) => finrank ℝ S) f

def energy (M : Matrix I J ℝ) := ∑ j, ∑ i, M i j ^ 2

lemma energy_nonneg (M : Matrix I J ℝ) : 0 ≤ energy M :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

lemma trace_gram (M : Matrix I J ℝ) : (Mᵀ * M).trace = energy M := by
  simp only [trace,diag_apply,Matrix.mul_apply,transpose_apply,energy,sq]

lemma sum_inj_le {f : I → J} (hf : Function.Injective f) (g : J → ℝ)
    (hg : ∀ j, 0 ≤ g j) : ∑ i, g (f i) ≤ ∑ j, g j := by
  classical
  rw [←sum_image hf.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hg j)

lemma energy_sub {K L : Type} [Fintype K] [Fintype L] (M : Matrix I J ℝ)
    {r : K → I} {c : L → J} (hr : Function.Injective r) (hc : Function.Injective c) :
    energy (M.submatrix r c) ≤ energy M := by
  unfold energy
  refine le_trans ?_ (sum_inj_le hc _ (fun _ => sum_nonneg fun _ _ => sq_nonneg _))
  exact sum_le_sum fun j _ => sum_inj_le hr (fun i => M i (c j)^2) (fun _ => sq_nonneg _)

end Spread.ATG
