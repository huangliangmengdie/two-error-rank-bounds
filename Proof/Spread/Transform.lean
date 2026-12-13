module

public import Spread.Switch

/-! The dimension-independent identity for a complete finite-field spread.
The variance is a sum of squares grouped by the product of two field
elements. The fourth-moment deficit is the ungrouped sum of squares. -/
@[expose] public section
noncomputable section
namespace Spread
open Finset
variable {K : Type} [Field K] [Fintype K] [System K] [DecidableEq K]

def folded (F : K → K → ℝ) := ∑ w, (∑ a, F a (w/a))^2
def plain (F : K → K → ℝ) := ∑ a, ∑ b, F a b ^ 2

def scan (v : Vec K) (k t : K) := ∑ x, edge v k x (t*x)

lemma walsh_scan (v : Vec K) (k w : K) :
    walsh (scan v k) w = 2 * ∑ x, rect v k x (w/x) := by
  unfold walsh scan
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x = 0
  · simp [hx,rect,walsh]
  rw [rect,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  unfold walsh
  rw [←scale hx (fun y => c (w/x*y) * edge v k x y)]
  refine sum_congr rfl fun t _ => ?_
  rw [show w/x*(x*t)=w*t by field_simp, mul_comm x t]

omit [DecidableEq K] in
lemma fold_change (v : Vec K) {k : K} (hk : k ≠ 0) :
    folded (tile v k) = folded (rect v k) := by
  unfold folded
  rw [←scale (mul_ne_zero hk hk) (fun w => (∑ a, tile v k a (w/a))^2)]
  refine sum_congr rfl fun w _ => ?_
  rw [←scale hk (fun a => tile v k a (k*k*w/a))]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  unfold tile
  rw [mul_div_cancel_left₀ _ hk]
  have h : k*k*w/(k*x)/k = w/x := by
    by_cases hx : x = 0
    · simp [hx]
    field_simp
  rw [h]

omit [DecidableEq K] in
lemma plain_change (v : Vec K) {k : K} (hk : k ≠ 0) :
    plain (tile v k) = plain (rect v k) := by
  unfold plain
  rw [←scale hk (fun a => ∑ b, tile v k a b ^ 2)]
  refine sum_congr rfl fun x _ => ?_
  rw [←scale hk (fun b => tile v k (k*x) b ^ 2)]
  simp only [tile,mul_div_cancel_left₀ _ hk]

lemma d_step (v : Vec K) (k : K) :
    dim K * (∑ a, (∑ x, flow v none k a x)^2) = 4 * folded (tile v k) := by
  by_cases hk : k = 0
  · simp [hk,folded]
  rw [fold_change v hk,Fintype.sum_option]
  simp [flow_edge]
  have h := walsh_dot (scan v k) (scan v k)
  simp only [← sq,walsh_scan,mul_pow,←mul_sum] at h
  rw [show (2:ℝ)^2=4 by norm_num] at h
  exact h.symm

lemma g_step (v : Vec K) (k : K) :
    dim K * (∑ a, ∑ x, flow v none k a x^2) = 4 * plain (tile v k) := by
  by_cases hk : k = 0
  · simp [hk,plain]
  rw [plain_change v hk,Fintype.sum_option]
  simp [flow_edge]
  unfold plain
  rw [sum_comm,mul_sum,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x = 0
  · simp [hx,rect,walsh]
  rw [show (∑ t, edge v k x (t*x)^2) = (∑ z, edge v k x z^2) from Equiv.sum_comp (Equiv.mulRight₀ x hx) (fun z => edge v k x z ^ 2)]
  have h := walsh_dot (edge v k x) (edge v k x)
  simp only [← sq] at h
  rw [←h,mul_sum]
  exact sum_congr rfl fun i _ => by unfold rect;ring

lemma localD_formula (v : Vec K) (b : Rows K) :
    dim K * localD v b = 4 * ∑ k, folded (tile (chart v b) k) := by
  rw [(verticalize v b).1,localD,mul_sum,mul_sum]
  exact sum_congr rfl fun k _ => d_step _ k

lemma localG_formula (v : Vec K) (b : Rows K) :
    dim K * localG v b = 4 * ∑ k, plain (tile (chart v b) k) := by
  rw [(verticalize v b).2,localG,mul_sum,mul_sum]
  exact sum_congr rfl fun k _ => g_step _ k

theorem D_formula {v : Vec K} (hv : UnitState v) :
    (dim K)^2 * D v = 8 * ∑ b, ∑ k, folded (tile (chart v b) k) := by
  rw [sq,mul_assoc,variance_flows hv]
  change dim K * (2 * ∑ b, localD v b) = _
  rw [mul_left_comm,mul_sum]
  simp_rw [localD_formula,←mul_sum]
  ring

theorem G_formula {v : Vec K} (hv : UnitState v) :
    (dim K)^2 * G v = 8 * ∑ b, ∑ k, plain (tile (chart v b) k) := by
  rw [sq,mul_assoc,magic_flows hv]
  change dim K * (2 * ∑ b, localG v b) = _
  rw [mul_left_comm,mul_sum]
  simp_rw [localG_formula,←mul_sum]
  ring

/-- Signed extension of the fifteen-square identity. In each tile the
entries with the same product are added before squaring in the first
term, and squared separately in the second. -/
theorem product_fibres {v : Vec K} (hv : UnitState v) :
    (dim K)^2 * T v = 4 * ∑ b, ∑ k,
      (folded (tile (chart v b) k) - plain (tile (chart v b) k)) := by
  simp only [sum_sub_distrib]
  linarith only [D_formula hv,G_formula hv,congrArg (fun t => dim K^2 * t) (correction_eq v)]

end Spread
