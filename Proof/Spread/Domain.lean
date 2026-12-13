module

public import Spread.Walsh
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum

/-! Sums on a punctured binary field. -/
@[expose] public section
noncomputable section
namespace Spread.NT
open Finset

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [System K]

omit [Fintype K] [DecidableEq K] in
lemma char_two (K : Type) [Field K] [System K] : CharP K 2 := by
  apply (CharP.charP_iff_prime_eq_zero Nat.prime_two).2
  rw [Nat.cast_ofNat,←one_add_one_eq_two,twice]

scoped instance (priority := high) instChar (K : Type) [Field K] [System K] :
    CharP K 2 := char_two K


section Numerals
omit [Fintype K] [DecidableEq K]
lemma three : (3:K) = 1 := by rw [show (3:K) = 2+1 by ring,CharTwo.two_eq_zero,zero_add]
lemma four : (4:K) = 0 := by rw [show (4:K) = 2+2 by ring,CharTwo.two_eq_zero,zero_add]
lemma five : (5:K) = 1 := by rw [show (5:K) = 4+1 by ring,four,zero_add]
lemma six : (6:K) = 0 := by rw [show (6:K) = 4+2 by ring,four,CharTwo.two_eq_zero,zero_add]
lemma eight : (8:K) = 0 := by rw [show (8:K) = 4+4 by ring,four,zero_add]
end Numerals

/-- Normalize an equality of field expressions in characteristic two. -/
scoped macro "bin_ring" : tactic =>
   `(tactic| (first | ring1 | (rw [←sub_eq_zero, sub_eq_add_neg,CharTwo.neg_eq];     ring_nf;     simp only [CharTwo.two_eq_zero, three, four, five, six, eight, mul_zero, zero_mul,       mul_one, one_mul, add_zero, zero_add, twice])))

def nz (K : Type) [Field K] [Fintype K] [DecidableEq K] : Finset K := univ.erase 0
def good (K : Type) [Field K] [Fintype K] [DecidableEq K] : Finset K := (nz K).erase 1

section Sum
variable {A : Type} [AddCommMonoid A]
omit [System K]
@[simp] lemma mem_nz {x : K} : x ∈ nz K ↔ x ≠ 0 := by simp [nz]
@[simp] lemma mem_good {x : K} : x ∈ good K ↔ x ≠ 0 ∧ x ≠ 1 := by
  simp [good,and_comm]
lemma split_zero (f : K → A) : ∑ x, f x = f 0 + ∑ x ∈ nz K, f x :=
  (add_sum_erase _ _ (mem_univ 0)).symm
lemma split_one (f : K → A) : ∑ x ∈ nz K, f x = f 1 + ∑ x ∈ good K, f x :=
  (add_sum_erase _ _ (mem_nz.mpr one_ne_zero)).symm
lemma split_good (f : K → A) : ∑ x, f x = f 0 + (f 1 + ∑ x ∈ good K, f x) := by
  rw [split_zero,split_one]
lemma nz_sum (f : K → A) (h : f 0 = 0) : ∑ x ∈ nz K, f x = ∑ x, f x := by
  rw [split_zero f,h,zero_add]
lemma good_sum (f : K → A) (h : f 0 = 0) (e : f 1 = 0) :
    ∑ x ∈ good K, f x = ∑ x, f x := by rw [split_good f,h,e,zero_add,zero_add]

lemma scale_nz {s : K} (hs : s ≠ 0) (f : K → A) :
    ∑ x ∈ nz K, f (s*x) = ∑ x ∈ nz K, f x := by
  refine sum_nbij' (fun x => s*x) (fun x => x/s) ?_ ?_ ?_ ?_ (by intros; rfl)
  · exact fun x hx => mem_nz.mpr (mul_ne_zero hs (mem_nz.mp hx))
  · exact fun x hx => mem_nz.mpr (div_ne_zero (mem_nz.mp hx) hs)
  · exact fun x _ => mul_div_cancel_left₀ _ hs
  · exact fun x _ => mul_div_cancel₀ _ hs

lemma inv_nz (f : K → A) : ∑ x ∈ nz K, f (x⁻¹) = ∑ x ∈ nz K, f x := by
  exact sum_nbij' Inv.inv Inv.inv (by simp) (by simp) (by simp) (by simp) (by intros;rfl)

lemma inv_good (f : K → A) : ∑ x ∈ good K, f (x⁻¹) = ∑ x ∈ good K, f x := by
  exact sum_nbij' Inv.inv Inv.inv (by simp) (by simp) (by simp) (by simp) (by intros;rfl)

lemma div_nz {s : K} (hs : s ≠ 0) (f : K → A) :
    ∑ x ∈ nz K, f (s/x) = ∑ x ∈ nz K, f x := by
  simp only [div_eq_mul_inv]
  exact (inv_nz (fun x => f (s*x))).trans (scale_nz hs f)

end Sum

section Sum
variable {A : Type} [AddCommMonoid A]
lemma plus_good {x : K} (hx : x ∈ good K) : x+1 ∈ good K := by
  simp [mem_good] at hx ⊢
  exact ⟨hx.2,hx.1⟩

lemma shift_good (f : K → A) : ∑ x ∈ good K, f (x+1) = ∑ x ∈ good K, f x := by
  exact sum_nbij' (· + 1) (· + 1) (fun _ => plus_good) (fun _ => plus_good)
    (by simp) (by simp) (by intros;rfl)

omit [Fintype K] [DecidableEq K] in
lemma sq_inj : Function.Injective (fun x : K => x^2) := by
  intro a b h
  simpa only [CharTwo.neg_eq,or_self] using sq_eq_sq_iff_eq_or_eq_neg.mp h

omit [DecidableEq K] in
lemma sq_bij : Function.Bijective (fun x : K => x^2) :=
  Finite.injective_iff_bijective.mp sq_inj

omit [DecidableEq K] in
lemma sq_sum (f : K → A) : ∑ x, f (x^2) = ∑ x, f x :=
  Equiv.sum_comp (Equiv.ofBijective _ sq_bij) f

lemma sq_nz (f : K → A) : ∑ x ∈ nz K, f (x^2) = ∑ x ∈ nz K, f x := by
  apply sum_nbij (fun x => x^2)
  · simp
  · exact sq_inj.injOn
  · intro x hx
    obtain ⟨y,rfl⟩ := sq_bij.surjective x
    exact ⟨y,by simpa using hx,rfl⟩
  · intros;rfl

lemma sq_good (f : K → A) : ∑ x ∈ good K, f (x^2) = ∑ x ∈ good K, f x := by
  have t (x : K) : x^2 = 1 ↔ x = 1 := by
    rw [sq_eq_one_iff,CharTwo.neg_eq,or_self]
  apply sum_nbij (fun x => x^2)
  · simp [t]
  · exact sq_inj.injOn
  · intro x hx
    obtain ⟨y,rfl⟩ := sq_bij.surjective x
    exact ⟨y,by simpa [t] using hx,rfl⟩
  · intros;rfl
end Sum

omit [System K] in
lemma nz_const (a : ℝ) : ∑ _ ∈ nz K, a = (dim K-1)*a := by
  have h := split_zero (fun _ : K => a)
  simp only [sum_const,card_univ,nsmul_eq_mul] at h ⊢
  unfold dim
  linarith

omit [System K] in
lemma good_const (a : ℝ) : ∑ _ ∈ good K, a = (dim K-2)*a := by
  have h := split_one (fun _ : K => a)
  rw [nz_const] at h
  linarith

lemma nz_orth (a : K) : ∑ x ∈ nz K, c (a*x) = (if a = 0 then dim K else 0)-1 := by
  rw [←c_sum,split_zero (fun x => c (a*x)),mul_zero,c_zero];ring
lemma nz_char : ∑ x ∈ nz K, c x = -1 := by
  simpa using nz_orth (1:K)
lemma good_char : ∑ x ∈ good K, c x = -1 - c (1:K) := by
  have h := nz_char (K:=K)
  rw [split_one] at h
  linarith

end Spread.NT
