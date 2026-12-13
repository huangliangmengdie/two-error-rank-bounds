module

public import Spread.ATGMinor

/-! The energy that can be saved by subtracting a matrix of rank s is
at most s. Retaining the remainder gives a stronger log-determinant bound. -/
@[expose] public section
noncomputable section
namespace Spread.ATG
open Matrix Finset Module
open scoped Matrix
variable {I : Type} [Fintype I]

theorem projection (A : Matrix I I ℝ) :
    ∃ P : Matrix I I ℝ, Pᵀ=P ∧ P*P=P ∧ P*A=A ∧ P.trace=(A.rank:ℝ) := by
  obtain ⟨c,_,e⟩ := columns A (m:=A.rank) rfl
  let C := A.submatrix id c
  have ec : C.rank = A.rank := by
    exact (rank_eq_finrank_span_cols C).trans ((congrArg
      (fun S : Submodule ℝ (I → ℝ) => finrank ℝ S) e).trans (rank_eq_finrank_span_cols A).symm)
  let B := Cᵀ * C
  have u : IsUnit B.det := full_rank (by rw [show B = Cᵀ*C from rfl,rank_transpose_mul_self,
    Fintype.card_fin,ec])
  let P := C * B⁻¹ * Cᵀ
  have fixed : P*C=C := by
    unfold P
    rw [Matrix.mul_assoc,Matrix.mul_assoc,show Cᵀ*C = B from rfl,nonsing_inv_mul _ u,Matrix.mul_one]
  refine ⟨P,?_,?_,?_,?_⟩
  · have sym : Bᵀ=B := by rw [show B = Cᵀ*C from rfl,transpose_mul,transpose_transpose]
    rw [show P = C * B⁻¹ * Cᵀ from rfl,transpose_mul,transpose_transpose,
      transpose_mul,transpose_nonsing_inv,sym,Matrix.mul_assoc]
  · conv_lhs => rhs; unfold P
    rw [←Matrix.mul_assoc,←Matrix.mul_assoc,fixed]
  · have h (i : I) : A.col i ∈ LinearMap.range C.mulVecLin := by
      rw [range_mulVecLin]
      change A.col i ∈ Submodule.span ℝ (Set.range (A.col ∘ c))
      rw [e]
      exact Submodule.subset_span (Set.mem_range_self _)
    ext i j
    have a : P *ᵥ A.col j = A.col j := by
      obtain ⟨v,hv⟩ := h j
      rw [←hv,mulVecLin_apply,mulVec_mulVec,fixed]
    exact congrFun a i
  · unfold P
    rw [trace_mul_cycle,show Cᵀ*C=B from rfl,mul_nonsing_inv B u,trace_one,Fintype.card_fin]

def saving (A : Matrix I I ℝ) := 2 * A.trace - energy A

lemma product_trace (P A : Matrix I I ℝ) : (Pᵀ * A).trace = ∑ j, ∑ i, P i j * A i j := by
  simp only [trace,diag_apply,Matrix.mul_apply,transpose_apply]

lemma line_bound (A : Matrix I I ℝ) (t : ℝ) :
    0 ≤ energy A - 2*t*A.trace + t^2*A.rank := by
  obtain ⟨P,sy,h₁,h₂,tr⟩ := projection A
  have q : energy P = A.rank := by rw [←trace_gram,sy,h₁,tr]
  have c : (Pᵀ * A).trace = A.trace := by rw [sy,h₂]
  rw [←q,←c,product_trace,energy,energy,mul_sum,mul_sum,←sum_sub_distrib,←sum_add_distrib]
  apply sum_nonneg
  intro j _
  rw [mul_sum,mul_sum,←sum_sub_distrib,←sum_add_distrib]
  exact sum_nonneg fun i _ => by
    nlinarith only [sq_nonneg (A i j - t * P i j)]

lemma saving_le (A : Matrix I I ℝ) : saving A ≤ A.rank := by
  unfold saving
  linarith only [line_bound A 1]

lemma energy_saving (A : Matrix I I ℝ) :
    energy A + 2*saving A ≤ 4*A.rank := by
  unfold saving
  linarith only [line_bound A 2]

end Spread.ATG
