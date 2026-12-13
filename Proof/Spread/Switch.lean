module

public import Spread.Rectangle

/-! Normalize the two additive side lengths by k. A second Walsh transform
and the cycle switch give a linear relation among the squared entries. -/
@[expose] public section
noncomputable section
namespace Spread
open Finset
variable {K : Type} [Field K] [Fintype K] [System K] [DecidableEq K]

def tile (v : Vec K) (k a b : K) := rect v k (a/k) (b/k)
def active (a : K) : Prop := c a = -1
omit [Fintype K] [DecidableEq K] in
lemma active_ne {a : K} (ha : active a) : a ≠ 0 := by
  rintro rfl
  norm_num [active] at ha

omit [DecidableEq K] in
@[simp] lemma tile_zero (v : Vec K) (a b : K) : tile v 0 a b = 0 := by
  simp [tile,rect,walsh]

lemma tile_symm (v : Vec K) (k a b : K) : tile v k a b = tile v k b a :=
  rectangle_symm v k _ _

omit [DecidableEq K] in
lemma tile_vanish (v : Vec K) {b : K} (h : ¬ active b) (k a : K) : tile v k a b = 0 := by
  by_cases hk : k = 0
  · simp [hk]
  exact rect_support v (by rw [mul_div_cancel₀ _ hk];exact (sign b).resolve_right h) _

def table (v : Vec K) (a b : K) := ∑ k, tile v k a b ^ 2

theorem table_symm (v : Vec K) (a b : K) : table v a b = table v b a :=
  sum_congr rfl fun k _ => by rw [tile_symm]

omit [DecidableEq K] in
theorem table_right (v : Vec K) {b : K} (h : ¬active b) (a : K) :
    table v a b = 0 := by simp [table,tile_vanish v h]

lemma rect_square_walsh (v : Vec K) (k x l : K) :
    ∑ y, c (l*y) * rect v k x y ^ 2 =
    dim K / 4 * ∑ z, edge v k x z * edge v k x (z+l) := by
  let f := edge v k x
  have h := walsh_dot f (fun i => f (i+l))
  simp_rw [walsh_shift] at h
  calc
    _ = (∑ y, walsh f y * (c (y*l) * walsh f y)) / 4 := by
      rw [sum_div]
      exact sum_congr rfl fun y _ => by rw [mul_comm y l]; unfold rect f; ring
    _ = _ := by rw [h]; unfold f;ring

lemma tile_square_walsh (v : Vec K) {k : K} (hk : k ≠ 0) (a l : K) :
    ∑ y, c (l*y) * tile v k a y ^ 2 =
    dim K / 4 * ∑ z, edge v k (a/k) z * edge v k (a/k) (z+l*k) := by
  rw [←scale hk (fun y => c (l*y)*tile v k a y^2)]
  simp only [tile,mul_div_cancel_left₀ _ hk,←mul_assoc]
  exact rect_square_walsh v k (a/k) (l*k)

def test (v : Vec K) (a b : K) := ∑ y, c (b/a*y) * table v a y

theorem switch (v : Vec K) {a b : K} (ha : active a) (hb : active b) :
    test v a b = test v b a := by
  have an := active_ne ha
  have bn := active_ne hb
  have e : b/a ≠ 0 := div_ne_zero bn an
  unfold test table
  simp only [mul_sum]
  rw [sum_comm,sum_comm (f:=fun y k => c (a/b*y) * tile v k b y^2)]
  rw [← scale e (fun l => ∑ y, c (a/b*y) * tile v l b y^2)]
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : k = 0
  · simp [hk]
  have hl := mul_ne_zero e hk
  rw [tile_square_walsh v hk,tile_square_walsh v hl,
    show b/(b/a*k)=a/k by field_simp,show a/b*(b/a*k)=k by field_simp]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  apply cycle
  · rw [mul_div_cancel₀ _ hk]; exact ha
  rw [show b/a*k*(a/k)=b by field_simp]
  exact hb

end Spread
