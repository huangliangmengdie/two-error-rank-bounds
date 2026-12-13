module

public import Spread.Pauli

/-! Row variances and the directed products of anticommuting observables. -/
@[expose] public section
noncomputable section
namespace Spread
open Finset
open scoped ComplexConjugate

variable {K : Type} [Field K] [Fintype K] [System K]

/-- Squared Fourier norm, including the trivial coefficient. -/
def second (f : RealVec K) := ∑ x, (f x)^2
/-- This equals d² times the cubic probability sum. -/
def third (f : RealVec K) := ∑ x, ∑ y, f x * f y * f (x+y)

def variance (f : RealVec K) := third f - (second f)^2
def magic (f : RealVec K) := ∑ x, (f x)^2 * (1-(f x)^2)
def correction (f : RealVec K) := (variance f - magic f)/2

def D (v : Vec K) := ∑ a, variance (r v a)
def G (v : Vec K) := ∑ a, magic (r v a)
def T (v : Vec K) := ∑ a, correction (r v a)

theorem correction_eq (v : Vec K) : 2*T v = D v - G v := by
  unfold T D G correction
  rw [←sum_div,sum_sub_distrib]
  ring

def mix (v : Vec K) (a : Rows K) (i : K) := ∑ x, (r v a x:ℂ) * op a x v i

lemma pair_mix (v w : Vec K) (a : Rows K) :
    pair (mix v a) w = ∑ x, (r v a x:ℂ) * pair (op a x v) w := by
  simp only [pair,mix,map_sum,map_mul,Complex.conj_ofReal,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma mix_mean (v : Vec K) (a : Rows K) : pair (mix v a) v = (second (r v a) : ℂ) := by
  simp only [pair_mix,hermitian,expect,second,Complex.ofReal_sum,Complex.ofReal_mul,sq]

lemma mix_weight (v : Vec K) (a : Rows K) : weight (mix v a) = third (r v a) := by
  have e (x : K) : pair (op a x v) (mix v a) =
      ∑ y, (r v a y : ℂ) * pair (op a x v) (op a y v) := by
    simp only [pair,mix,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  apply Complex.ofReal_injective
  rw [←self_pair,pair_mix]
  simp only [e,hermitian,row_mul,expect,third,Complex.ofReal_sum,Complex.ofReal_mul,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def flow (v : Vec K) (b : Rows K) (k : K) (a : Rows K) (x : K) :=
  r v a x * (pair (op a x v) (op b k v)).im

lemma flow_add (v : Vec K) (b : Rows K) (k : K) (a : Rows K) :
    ∑ x, flow v b k a x = (pair (mix v a) (op b k v)).im := by
  simp [pair_mix,flow,Complex.im_sum]

@[simp] lemma flow_row (v : Vec K) (a : Rows K) (x k : K) :
    flow v a k a x = 0 := by
  rw [flow,hermitian,row_mul,expect,Complex.ofReal_im,mul_zero]

@[simp] lemma flow_zero (v : Vec K) (b : Rows K) (k : K) (a : Rows K) :
    flow v b k a 0 = 0 := by
  rw [flow,op_zero,expect,Complex.ofReal_im,mul_zero]

@[simp] lemma flow_trivial (v : Vec K) (b a : Rows K) (x : K) :
    flow v b 0 a x = 0 := by
  rw [flow,op_zero,hermitian,expect,Complex.ofReal_im,mul_zero]

variable [DecidableEq K]
/-- The imaginary coefficients of a rank-one operator of real trace. -/
lemma imag_frame (u v : Vec K) (z : ℝ) (hz : pair u v = z) :
    2 * (∑ b, ∑ k, (pair u (op b k v)).im^2) =
      dim K * (weight u * weight v - z^2) := by
  have h (b : Rows K) (k : K) :
      pair u (op b k v) * pair v (op b k u) -
        pair u (op b k v) * pair u (op b k v) =
      conj (pair u (op b k v)) * pair u (op b k v) -
        pair u (op b k v) * pair u (op b k v) := by
    rw [pair_flip,hermitian v u,mul_comm (pair u (op b k v)) (pair v (op b k u))]
  have h1 := pauli_frame u v v u
  have h2 := pauli_frame u v u v
  have h3 := congrArg₂ (· - ·) h1 h2
  have hz' : pair v u = z := by rw [←pair_flip,hz,Complex.conj_ofReal]
  simp only [frameSum,op_zero,hz,hz',self_pair,sub_sub_sub_cancel_right] at h3
  rw [←sum_sub_distrib] at h3
  simp_rw [←sum_sub_distrib,h] at h3
  have h4 := congrArg Complex.re h3
  have step (t : ℂ) : (conj t * t - t * t).re = 2*t.im^2 := by
    simp only [Complex.sub_re,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  simp only [Complex.re_sum,step,←mul_sum,←Complex.ofReal_mul,←Complex.ofReal_sub,
    Complex.ofReal_re] at h4
  rw [h4];ring

theorem purity {v : Vec K} (hv : UnitState v) :
    ∑ a, (second (r v a) - 1) = dim K - 1 := by
  have h := pauli_frame v v v v
  unfold UnitState at hv
  rw [frameSum] at h
  simp only [op_zero,self_pair,hv,Complex.ofReal_one,mul_one,expect,←sq,
    ←Complex.ofReal_pow,←Complex.ofReal_sum,one_pow,←Complex.ofReal_sub] at h
  have g := Complex.ofReal_injective h
  rw [sum_sub_distrib]
  simp only [second,sum_const,card_univ,Fintype.card_option,nsmul_eq_mul,Nat.cast_add,
    Nat.cast_one,mul_one]
  unfold dim at *
  linarith

theorem variance_flows {v : Vec K} (hv : UnitState v) :
    dim K * D v = 2 * ∑ b, ∑ k, ∑ a, (∑ x, flow v b k a x)^2 := by
  simp only [flow_add]
  unfold D
  conv_rhs =>
    arg 2
    arg 2
    ext b
    rw [sum_comm]
  rw [sum_comm (f:=fun b a => ∑ k, (pair (mix v a) (op b k v)).im ^ 2),mul_sum,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  have h := imag_frame (mix v a) v _ (mix_mean v a)
  rw [mix_weight,show weight v = 1 from hv,mul_one] at h
  exact h.symm

lemma magic_one {v : Vec K} (hv : UnitState v) (a : Rows K) (x : K) :
    dim K * (r v a x ^ 2 * (1-r v a x ^ 2)) =
    2 * ∑ b, ∑ k, flow v b k a x ^ 2 := by
  have h := imag_frame (op a x v) v (r v a x) (by rw [hermitian,expect])
  have e : weight (op a x v) = 1 := by
    apply Complex.ofReal_injective
    rw [←self_pair,op_unitary,self_pair,show weight v = 1 from hv]
  rw [e,show weight v = 1 from hv,mul_one] at h
  simp only [flow,mul_pow,←mul_sum]
  rw [mul_left_comm (2 : ℝ),h]
  ring

theorem magic_flows {v : Vec K} (hv : UnitState v) :
    dim K * G v = 2 * ∑ b, ∑ k, ∑ a, ∑ x, flow v b k a x^2 := by
  unfold G magic
  have m {A B C E : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype E]
      (f : A → B → C → E → ℝ) :
      ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
    have e := sum_comm (s:=univ) (t:=univ) (f:=fun (u : A × B) (w : C × E) =>
      f u.1 u.2 w.1 w.2)
    simpa only [Fintype.sum_prod_type] using e
  rw [← m (fun a x b k => flow v b k a x ^ 2)]
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum,mul_sum]
  exact sum_congr rfl fun x _ => magic_one hv a x

end Spread
