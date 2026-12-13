module

public import Spread.ATGSource

/-! Keeping an arbitrary set of output symbols gives an integral
approximation. The optimal dyadic rank is attained because possible
ranks are natural numbers and retaining all symbols is feasible. -/
@[expose] public section
noncomputable section
namespace Spread.ATG
open Matrix Finset
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]

def keep (f : J → I) (b : ℕ) (s : Finset I) : Matrix I J ℤ :=
  Matrix.of fun i j => if i ∈ s ∧ i=f j then 2^b else 0

omit [Fintype I] in
theorem keep_rank (f : J → I) (b : ℕ) (s : Finset I) :
    (cast (keep f b s)).rank ≤ s.card := by
  let Z := cast (keep f b s)
  let U : Matrix I (↥s) ℝ := Matrix.of fun i y => if i=y.val then 1 else 0
  let V : Matrix (↥s) J ℝ := Matrix.of fun y j => Z y.val j
  have e : Z = U * V := by
    ext i j
    by_cases h : i ∈ s
    · let z : ↥s := ⟨i,h⟩
      have hz (y : ↥s) : i = y.val ↔ z=y := ⟨fun he => Subtype.ext he,fun he => congrArg Subtype.val he⟩
      simp only [Matrix.mul_apply,U,V,Matrix.of_apply,hz,ite_mul,one_mul,zero_mul,
        Fintype.sum_ite_eq]
      rfl
    have h' (y : ↥s) : i ≠ y.val := fun he => h (he.symm ▸ y.property)
    simp [Matrix.mul_apply,U,h',Z,cast,keep,h]
  rw [show cast (keep f b s) = U * V from e]
  simpa using (Matrix.rank_mul_le_left U V).trans U.rank_le_card_width

omit [Fintype J] in
theorem keep_err (f : J → I) (b q : ℕ) (s : Finset I) (j : J) :
    err f (approx b q (keep f b s) 0) j = if f j ∈ s then 0 else 1 := by
  have e (i : I) : (incidence f i j - approx b q (keep f b s) 0 i j)^2 =
      if i=f j then (if f j ∈ s then (0:ℝ) else 1) else 0 := by
    by_cases h : i=f j
    · subst i
      by_cases hs : f j ∈ s <;> simp [incidence,approx,cast,keep,hs]
    simp [incidence,approx,cast,keep,h]
  simp only [err,e,Fintype.sum_ite_eq']

def Fits (f : J → I) (b q : ℕ) (ε : ℝ) (Z G : Matrix I J ℤ) : Prop :=
  energy (incidence f - approx b q Z G) ≤ ε^2*Fintype.card J

theorem keep_loss (f : J → I) (b q : ℕ) (s : Finset I) :
    energy (incidence f - approx b q (keep f b s) 0) =
      ∑ j, if f j ∈ s then (0:ℝ) else 1 := by
  change (∑ j, err f (approx b q (keep f b s) 0) j) = _
  simp_rw [keep_err]

theorem feasible (f : J → I) (b q : ℕ) (ε : ℝ) :
    ∃ r : ℕ, ∃ Z G : Matrix I J ℤ, Fits f b q ε Z G ∧ (cast Z).rank = r := by
  refine ⟨_,keep f b univ,0,?_,rfl⟩
  rw [Fits,keep_loss]
  simpa using mul_nonneg (sq_nonneg ε) (Nat.cast_nonneg (α:=ℝ) (Fintype.card J))

open Classical in
def optimum (f : J → I) (b q : ℕ) (ε : ℝ) := Nat.find (feasible f b q ε)

theorem attain (f : J → I) (b q : ℕ) (ε : ℝ) :
    ∃ Z G : Matrix I J ℤ, Fits f b q ε Z G ∧ (cast Z).rank = optimum f b q ε := by
  classical
  exact Nat.find_spec (feasible f b q ε)

theorem optimal {f : J → I} {b q : ℕ} {ε : ℝ}
    {Z G : Matrix I J ℤ} (h : Fits f b q ε Z G) :
    optimum f b q ε ≤ (cast Z).rank := by
  classical
  exact Nat.find_min' (feasible f b q ε) ⟨Z,G,h,rfl⟩

end Spread.ATG
