module

public import Spread.Charts

/-! The key transform. For any input state, a partial Walsh transform
of the imaginary products is symmetric in the two sides of an additive
rectangle. The second symmetry is a four-cycle switch. -/
@[expose] public section
noncomputable section
namespace Spread
open Finset
open scoped ComplexConjugate
variable {K : Type} [Field K] [Fintype K] [System K]

def coeff (v : Vec K) (x : K) := fourier (band v v x)

/-- Antisymmetric product on the directed edge from z to z+k. -/
def edge (v : Vec K) (k x z : K) :=
  (coeff v x z * conj (coeff v x (z+k))).im

lemma diag_coeff (v : Vec K) (t x k : K) :
    pair v (op none k (op (some t) x v)) = q t x * coeff v x (t*x+k) := by
  simp only [pair,vertical,finite_row,coeff,fourier,band,add_mul,c_add,
    Complex.ofReal_mul,mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem flow_edge (v : Vec K) (k t x : K) :
    flow v none k (some t) x = edge v k x (t*x) := by
  have h : (r v (some t) x : ℂ) = q t x * coeff v x (t*x) := by
    rw [←expect,factor_coeff]
    rfl
  rw [flow,←Complex.im_ofReal_mul,h,←pair_flip (op none k v),hermitian,diag_coeff,map_mul]
  rw [mul_mul_mul_comm,q_conj,one_mul]
  rfl

@[simp] theorem edge_reverse (v : Vec K) (k x z : K) :
    edge v k x (z+k) = -edge v k x z := by
  simp only [edge,add_twice,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

lemma coeff_conj (v : Vec K) (x z : K) :
    conj (coeff v x z) = c (z*x) * coeff v x z := by
  unfold coeff
  rw [←fourier_shift]
  simp only [fourier,band,map_sum,map_mul,Complex.conj_ofReal,add_twice,
    starRingEnd_self_apply]
  exact sum_congr rfl fun i _ => by ring

lemma edge_inactive (v : Vec K) {k x : K} (h : c (k*x) = 1) (z : K) :
    edge v k x z = 0 := by
  have e : conj (coeff v x z * conj (coeff v x (z+k))) =
      coeff v x z * conj (coeff v x (z+k)) := by
    rw [map_mul,starRingEnd_self_apply,coeff_conj,coeff_conj v x (z+k),
      add_mul,c_add,h,mul_one]
    ring
  have f := congrArg Complex.im e
  rw [Complex.conj_im] at f
  unfold edge
  linarith

@[simp] lemma edge_zero (v : Vec K) (k z : K) : edge v k 0 z = 0 :=
  edge_inactive v (by simp) z

lemma edge_pure (v : Vec K) {k x : K} (h : c (k*x) = -1) (z : K) :
    (coeff v x z * conj (coeff v x (z+k))).re = 0 := by
  have e : conj (coeff v x z * conj (coeff v x (z+k))) =
      -(coeff v x z * conj (coeff v x (z+k))) := by
    rw [map_mul,starRingEnd_self_apply,coeff_conj,coeff_conj v x (z+k),
      add_mul,c_add,h,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_one]
    ring
  have f := congrArg Complex.re e
  rw [Complex.conj_re,Complex.neg_re] at f
  linarith

/-- Two ways to split the same four coefficients into directed products. -/
theorem cycle (v : Vec K) {x k l : K} (h : c (k*x) = -1) (g : c (l*x) = -1)
    (z : K) : edge v k x z * edge v k x (z+l) =
      edge v l x z * edge v l x (z+k) := by
  have e :
      (coeff v x z * conj (coeff v x (z+k))) *
      (coeff v x (z+l) * conj (coeff v x (z+l+k))) =
      (coeff v x z * conj (coeff v x (z+l))) *
      (coeff v x (z+k) * conj (coeff v x (z+k+l))) := by
    rw [show z+l+k=z+k+l by ac_rfl,coeff_conj v x (z+k),coeff_conj v x (z+l),
      add_mul,add_mul,c_add,c_add,h,g]
    ring
  have f := congrArg Complex.re e
  rw [Complex.mul_re,Complex.mul_re (coeff v x z * conj (coeff v x (z+l))),
    edge_pure v h z,edge_pure v g z,zero_mul,zero_mul,zero_sub,zero_sub,neg_inj] at f
  exact f

/-- We keep both orientations of every edge, hence the factor 1/2. -/
def rect (v : Vec K) (k x y : K) := walsh (edge v k x) y / 2

lemma rect_support (v : Vec K) {k y : K} (h : c (k*y) = 1) (x : K) :
    rect v k x y = 0 := by
  have e := walsh_shift (edge v k x) k y
  rw [mul_comm y k,h,one_mul] at e
  simp only [walsh,edge_reverse,mul_neg,sum_neg_distrib] at e
  unfold rect walsh
  linarith

variable [DecidableEq K]
lemma rectangle_formula (v : Vec K) (k x y : K) :
    rect v k x y =
    ((dim K:ℂ) * ∑ i, (conj (v (i+y)) * v (i+y+x)) *
      (c (k*i) * (v i * conj (v (i+x))))).im / 2 := by
  let a := fun i => band v v x (i+y)
  let b := fun i => (c (k*i) : ℂ) * conj (band v v x i)
  have ea (z : K) : fourier a z = c (z*y) * coeff v x z :=
    fourier_shift (band v v x) y z
  have eb (z : K) : fourier b z = conj (coeff v x (z+k)) := by
    simp only [b,fourier,coeff,map_sum,map_mul,Complex.conj_ofReal,add_mul,
      c_add,Complex.ofReal_mul,mul_assoc]
  have t := congrArg Complex.im (fourier_dot a b)
  rw [Complex.im_sum] at t
  have key (z : K) : (fourier a z * fourier b z).im = c (y*z) * edge v k x z := by
    rw [ea,eb,mul_assoc,Complex.im_ofReal_mul,mul_comm z y]
    rfl
  simp_rw [key] at t
  unfold rect walsh
  rw [t]
  simp only [a,b,band,map_mul,starRingEnd_self_apply]

theorem rectangle_symm (v : Vec K) (k x y : K) :
    rect v k x y = rect v k y x := by
  rw [rectangle_formula,rectangle_formula]
  congr 3
  apply sum_congr rfl
  intro i _
  rw [show i+y+x=i+x+y by ac_rfl]
  ring

end Spread
