module

public import Spread.Walsh

/-! The commuting Pauli rows and the Hilbert--Schmidt identity for their
matrix coefficients. The vertical row is none. Each row includes its own
identity operator at zero. -/
@[expose] public section
noncomputable section
namespace Spread
open Finset
open scoped ComplexConjugate
variable {K : Type} [Field K] [System K]

def disp (a : Rows K) (x : K) := match a with
  | none => 0
  | some _ => x
def freq (a : Rows K) (x : K) := match a with
  | none => x
  | some t => t*x
def phase (a : Rows K) (x : K) : ℂ := match a with
  | none => 1
  | some t => q t x

/-- The action of the observable indexed by (row, label). -/
def op (a : Rows K) (x : K) (v : Vec K) (i : K) :=
  phase a x * c (freq a x * i) * v (i + disp a x)

@[simp] lemma op_zero (a : Rows K) (v : Vec K) : op a 0 v = v := by
  funext i
  cases a <;> simp [op,phase,disp,freq]
@[simp] lemma vertical (x : K) (v : Vec K) (i : K) :
    op none x v i = c (x*i) * v i := by simp [op,phase,disp,freq]
lemma finite_row (t x : K) (v : Vec K) (i : K) :
    op (some t) x v i = q t x * c (t*x*i) * v (i+x) := rfl
@[simp] lemma phase_sq (a : Rows K) (x : K) :
    phase a x ^ 2 = c (freq a x * disp a x) := by
  cases a <;> simp [phase,freq,disp]
@[simp] lemma phase_conj (a : Rows K) (x : K) :
    phase a x * conj (phase a x) = 1 := by cases a <;> simp [phase]
theorem row_mul (a : Rows K) (x y : K) (v : Vec K) :
    op a x (op a y v) = op a (x+y) v := by
  funext i
  cases a with
  | none => simp only [vertical,add_mul,c_add,Complex.ofReal_mul]; ring
  | some t =>
    simp only [finite_row, q_add, add_mul, mul_add, c_add, Complex.ofReal_mul]
    rw [show t*y*x = t*x*y by ring, add_assoc i x y]
    ring

variable [Fintype K]

def pair (u v : Vec K) : ℂ := ∑ i, conj (u i) * v i
def weight (v : Vec K) : ℝ := ∑ i, Complex.normSq (v i)
def UnitState (v : Vec K) : Prop := weight v = 1
def r (v : Vec K) (a : Rows K) (x : K) := (pair v (op a x v)).re

omit [System K] [Field K] in
@[simp] theorem self_pair (v : Vec K) : pair v v = (weight v : ℂ) := by
  simp only [pair,weight,Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self]
omit [System K] [Field K] in
@[simp] theorem pair_flip (u v : Vec K) : conj (pair u v) = pair v u := by
  simp only [pair,map_sum,map_mul,starRingEnd_self_apply]
  exact sum_congr rfl fun _ _ => mul_comm _ _
@[simp] lemma r_zero (v : Vec K) (a : Rows K) : r v a 0 = weight v := by
  simp [r]

theorem op_unitary (u v : Vec K) (a : Rows K) (x : K) :
    pair (op a x u) (op a x v) = pair u v := by
  unfold pair
  rw [← shift (disp a x) (fun i => conj (u i)*v i)]
  refine sum_congr rfl fun i _ => ?_
  simp only [op,map_mul,Complex.conj_ofReal]
  calc
    _ = phase a x * conj (phase a x) * ((c (freq a x*i) : ℂ) * c (freq a x*i)) *
        (conj (u (i+disp a x))*v (i+disp a x)) := by ring
    _ = _ := by rw [phase_conj,←Complex.ofReal_mul,c_mul]; simp

lemma hermitian (u v : Vec K) (a : Rows K) (x : K) :
    pair (op a x u) v = pair u (op a x v) := by
  simpa only [row_mul,twice,op_zero] using op_unitary u (op a x v) a x

lemma expect (v : Vec K) (a : Rows K) (x : K) :
    pair v (op a x v) = (r v a x : ℂ) := by
  have h := pair_flip v (op a x v)
  rw [hermitian] at h
  apply Complex.ext
  · rfl
  have h' := congrArg Complex.im h
  rw [Complex.conj_im] at h'
  rw [Complex.ofReal_im]
  linarith

def band (u v : Vec K) (x i : K) := conj (u i) * v (i+x)

lemma factor_coeff (u v : Vec K) (a : Rows K) (x : K) :
    pair u (op a x v) = phase a x * fourier (band u v (disp a x)) (freq a x) := by
  simp only [pair,op,fourier,band,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma fourier_shift (v : Vec K) (a x : K) :
    fourier (fun y => v (y+a)) x = c (x*a) * fourier v x := by
  unfold fourier
  rw [← shift a (fun y => (c (x*y):ℂ) * v (y+a)), mul_sum]
  simp only [add_twice, mul_add, c_add,Complex.ofReal_mul]
  exact sum_congr rfl fun _ _ => by ring

def productF (u v w h : Vec K) (x z : K) :=
  fourier (band u v x) z * fourier (fun i => band w h x (i+x)) z

lemma product_coeff (u v w h : Vec K) (a : Rows K) (x : K) :
    pair u (op a x v) * pair w (op a x h) =
      productF u v w h (disp a x) (freq a x) := by
  rw [factor_coeff,factor_coeff,productF,fourier_shift,←phase_sq]
  ring

variable [DecidableEq K]
/-- Counting one copy of the identity removes d duplicates. -/
def frameSum (f : Rows K → K → ℂ) := (∑ a, ∑ x, f a x) - dim K * f none 0

omit [System K] in
lemma cover (f : K → K → ℂ) :
    frameSum (fun a x => f (disp a x) (freq a x)) = ∑ x, ∑ z, f x z := by
  rw [frameSum,Fintype.sum_option]
  simp only [disp,freq]
  rw [sum_comm (f := fun t x => f x (t*x))]
  have e (x : K) : (∑ t, f x (t*x)) =
      (∑ z, f x z) + if x = 0 then (dim K:ℂ) * f 0 0 - ∑ z, f 0 z else 0 := by
    by_cases hx : x = 0
    · simp [hx,dim]
    rw [ite_eq_right hx,add_zero]
    exact Equiv.sum_comp (Equiv.mulRight₀ x hx) (f x)
  simp_rw [e]
  rw [sum_add_distrib]
  simp
  ring

theorem pauli_frame (u v w h : Vec K) :
    frameSum (fun a x => pair u (op a x v) * pair w (op a x h)) =
      (dim K : ℂ) * pair u h * pair w v := by
  simp_rw [product_coeff]
  rw [cover]
  simp only [productF,fourier_dot,band,add_twice]
  rw [←mul_sum,sum_comm,mul_assoc]
  congr 1
  unfold pair
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,← shift i (fun x => conj (u i)*h i * (conj (w x) * v x))]
  exact sum_congr rfl fun x _ => by rw [add_comm x i]; ring

end Spread
