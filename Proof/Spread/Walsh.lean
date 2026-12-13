module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Option
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! Real and complex Fourier transforms for a binary field with a specified
additive character. All transforms in this file are unnormalized. -/
@[expose] public section
noncomputable section
namespace Spread
open Finset
open scoped ComplexConjugate

/-- A binary field, together with the character and phase refinements for
the standard Pauli bases. The refinement can be chosen independently per row. -/
class System (K : Type) [Field K] where
  twice (x : K) : x + x = 0
  c : K → ℝ
  zero_c : c 0 = 1
  add_c (x y : K) : c (x+y) = c x * c y
  nontrivial : ∃ x, c x = -1
  q : K → K → ℂ
  zero_q (t : K) : q t 0 = 1
  add_q (t x y : K) : q t (x+y) = q t x * q t y * c (t*x*y)

export System (c q)

variable {K : Type} [Field K] [System K]

@[simp] theorem twice (x : K) : x + x = 0 := System.twice x
@[simp] theorem add_twice (x y : K) : x + y + y = x := by rw [add_assoc,twice,add_zero]
@[simp] theorem add_twice' (x y : K) : x + (x + y) = y := by rw [←add_assoc,twice,zero_add]
@[simp] theorem add_iff {x y : K} : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    simpa [h] using (add_twice x y).symm
  rintro rfl; exact twice x
@[simp] theorem c_zero : c (0:K) = 1 := System.zero_c
theorem c_add (x y : K) : c (x+y) = c x * c y := System.add_c _ _
@[simp] lemma c_mul (x : K) : c x * c x = 1 := by rw [←c_add,twice,c_zero]
@[simp] lemma c_sq (x : K) : c x ^ 2 = 1 := by rw [sq,c_mul]
lemma sign (x : K) : c x = 1 ∨ c x = -1 := by
  have h := c_sq x
  exact (sq_eq_one_iff).mp h
@[simp] lemma q_zero (t : K) : q t 0 = 1 := System.zero_q _
lemma q_add (t x y : K) : q t (x+y) = q t x * q t y * c (t*x*y) :=
  System.add_q _ _ _
@[simp] lemma q_sq (t x : K) : q t x ^ 2 = c (t*x*x) := by
  have h := q_add t x x
  rw [twice,q_zero,←sq] at h
  rw [← one_mul (c (t*x*x) : ℂ),h,mul_assoc,← Complex.ofReal_mul,c_mul,Complex.ofReal_one,mul_one]
@[simp] lemma q_norm (t x : K) : Complex.normSq (q t x) = 1 := by
  have h : Complex.normSq (q t x)^2 = 1 := by
    rw [←map_pow,q_sq,Complex.normSq_ofReal,c_mul]
  rcases sq_eq_one_iff.mp h with e | e
  · exact e
  linarith [Complex.normSq_nonneg (q t x)]
@[simp] lemma q_conj (t x : K) : q t x * conj (q t x) = 1 := by
  rw [Complex.mul_conj,q_norm,Complex.ofReal_one]
@[simp] lemma conj_q (t x : K) : conj (q t x) * q t x = 1 := by rw [mul_comm,q_conj]

abbrev Vec (K : Type) := K → ℂ
abbrev RealVec (K : Type) := K → ℝ
abbrev Rows (K : Type) := Option K

def dim (K : Type) [Fintype K] : ℝ := Fintype.card K
variable [Fintype K]
lemma dim_pos (K : Type) [Field K] [Fintype K] : 0 < dim K := by
  unfold dim
  positivity
lemma dim_ne (K : Type) [Field K] [Fintype K] : dim K ≠ 0 := (dim_pos K).ne'

omit [System K] in
theorem shift {V : Type} [AddCommMonoid V] (s : K) (f : K → V) :
    ∑ i, f (i+s) = ∑ i, f i := Equiv.sum_comp (Equiv.addRight s) f

omit [System K] in
theorem scale {V : Type} [AddCommMonoid V] {s : K} (h : s ≠ 0) (f : K → V) :
    ∑ i, f (s*i) = ∑ i, f i := Equiv.sum_comp (Equiv.mulLeft₀ s h) f

def walsh (v : RealVec K) (x : K) := ∑ y, c (x*y) * v y
def fourier (v : Vec K) (x : K) := ∑ y, (c (x*y) : ℂ) * v y

lemma c_cancel : (∑ x : K, c x) = 0 := by
  obtain ⟨s,hs⟩ := System.nontrivial (K:=K)
  have h := shift s c
  simp only [c_add,hs,mul_neg_one,sum_neg_distrib] at h
  linarith

lemma ite_mul_off {A : Type} [MulZeroClass A] (p : Prop) [Decidable p] (a b : A) :
    (if p then a else 0) * b = if p then a*b else 0 := by split <;> simp

variable [DecidableEq K]
lemma c_sum (a : K) : (∑ x, c (a*x)) = if a = 0 then dim K else 0 := by
  by_cases ha : a = 0
  · simp [ha,dim]
  rw [scale ha c,ite_eq_right ha,c_cancel]
lemma c_pair (a b : K) :
    ∑ x, c (a*x) * c (b*x) = if a = b then dim K else 0 := by
  simpa only [add_mul,c_add,add_iff] using c_sum (a+b)
lemma c_pairC (a b : K) :
    ∑ x, (c (a*x) : ℂ) * c (b*x) = if a = b then (dim K : ℂ) else 0 := by
  simpa only [Complex.ofReal_sum,Complex.ofReal_mul,apply_ite Complex.ofReal,Complex.ofReal_zero] using congrArg Complex.ofReal (c_pair a b)

omit [DecidableEq K] in
lemma walsh_shift (v : RealVec K) (a x : K) :
    walsh (fun y => v (y+a)) x = c (x*a) * walsh v x := by
  unfold walsh
  rw [← shift a (fun y => c (x*y) * v (y+a)), mul_sum]
  simp only [add_twice, mul_add, c_add]
  exact sum_congr rfl fun _ _ => by ring

lemma walsh_dot (v w : RealVec K) :
    ∑ x, walsh v x * walsh w x = dim K * ∑ x, v x * w x := by
  unfold walsh
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  have e (b : K) : (∑ x, c (x*b)*v b*(c (x*a)*w a)) =
      if b = a then dim K * (v b * w a) else 0 := by
    rw [← ite_mul_off, ← c_pair b a, sum_mul]
    exact sum_congr rfl fun x _ => by rw [mul_comm x a,mul_comm x b]; ring
  simp_rw [e]
  rw [Fintype.sum_ite_eq']

lemma fourier_dot (v w : Vec K) :
    ∑ x, fourier v x * fourier w x = (dim K : ℂ) * ∑ x, v x * w x := by
  unfold fourier
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  have e (b : K) : (∑ x, (c (x*b):ℂ)*v b*((c (x*a):ℂ)*w a)) =
      if b = a then (dim K:ℂ) * (v b * w a) else 0 := by
    rw [← ite_mul_off, ← c_pairC b a, sum_mul]
    exact sum_congr rfl fun x _ => by rw [mul_comm x a,mul_comm x b]; ring
  simp_rw [e]
  rw [Fintype.sum_ite_eq']

end Spread
