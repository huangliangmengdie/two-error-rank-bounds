module

public import Spread.Variance

/-! Coordinates for the standard Pauli spread.
The two generators are multiplication by a chirp and a normalized Fourier
transform. A row-dependent permutation and signs of observables are harmless. -/
@[expose] public section
noncomputable section
namespace Spread
open Finset
open scoped ComplexConjugate
variable {K : Type} [Field K] [Fintype K] [System K]

def localD (v : Vec K) (b : Rows K) :=
  ∑ k, ∑ a, (∑ x, flow v b k a x)^2
def localG (v : Vec K) (b : Rows K) :=
  ∑ k, ∑ a, ∑ x, flow v b k a x^2

structure MapRows (U : Vec K → Vec K) where
  row : Equiv.Perm (Rows K)
  label : Rows K → Equiv.Perm K
  iso : ∀ v w, pair (U v) (U w) = pair v w
  action : ∀ (a : Rows K) (x : K), ∃ s : ℝ, s^2 = 1 ∧
    ∀ v i, op (row a) (label a x) (U v) i = s * U (op a x v) i

lemma sign_phase {a b : ℂ} (ha : a^2 = b^2) :
    ∃ s : ℝ, s^2 = 1 ∧ a = s * b := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ha with h|h
  · exact ⟨1,by norm_num,by simpa using h⟩
  exact ⟨-1,by norm_num,by simpa using h⟩

namespace MapRows
variable {U : Vec K → Vec K} (m : MapRows U)
include m

lemma preserves_weight (v : Vec K) : weight (U v) = weight v := by
  apply Complex.ofReal_injective
  rw [←self_pair,←self_pair,m.iso]

lemma preserves_flow (v : Vec K) (b : Rows K) (k : K) :
    ∃ s : ℝ, s^2 = 1 ∧ ∀ a x,
     flow (U v) (m.row b) (m.label b k) (m.row a) (m.label a x) = s * flow v b k a x := by
  obtain ⟨s,hs,es⟩ := m.action b k
  refine ⟨s,hs,fun a x => ?_⟩
  obtain ⟨t,ht,et⟩ := m.action a x
  have g : pair (U v) (op (m.row a) (m.label a x) (U v)) =
      t * pair v (op a x v) := by
    rw [←m.iso v (op a x v)]
    simp only [pair,et,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have h : pair (op (m.row a) (m.label a x) (U v))
      (op (m.row b) (m.label b k) (U v)) = (↑(t*s):ℂ) * pair (op a x v) (op b k v) := by
    rw [←m.iso (op a x v) (op b k v)]
    simp only [pair,et,es,mul_sum,map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
    exact sum_congr rfl fun _ _ => by ring
  unfold flow r
  rw [g,h,Complex.re_ofReal_mul,Complex.im_ofReal_mul]
  have h1 := congrArg (fun z : ℝ => z * s * (pair v (op a x v)).re *
    (pair (op a x v) (op b k v)).im) ht
  linarith only [h1]

lemma covariant (v : Vec K) (b : Rows K) :
    localD (U v) (m.row b) = localD v b ∧ localG (U v) (m.row b) = localG v b := by
  constructor
  · unfold localD
    refine Fintype.sum_equiv (m.label b).symm _ _ ?_
    intro k
    obtain ⟨k,rfl⟩ := (m.label b).surjective k
    rw [Equiv.symm_apply_apply]
    obtain ⟨s,hs,e⟩ := m.preserves_flow v b k
    rw [←Equiv.sum_comp m.row]
    refine sum_congr rfl fun a _ => ?_
    rw [←Equiv.sum_comp (m.label a)]
    simp_rw [e,←mul_sum,mul_pow,hs,one_mul]
  unfold localG
  rw [←Equiv.sum_comp (m.label b)]
  refine sum_congr rfl fun k _ => ?_
  obtain ⟨s,hs,e⟩ := m.preserves_flow v b k
  rw [←Equiv.sum_comp m.row]
  refine sum_congr rfl fun a _ => ?_
  rw [←Equiv.sum_comp (m.label a)]
  simp_rw [e,mul_pow,hs,one_mul]

end MapRows

def shear (t : K) (v : Vec K) (i : K) := q t i * v i
def shearRow (t : K) := Equiv.optionCongr (Equiv.addRight t)

def shearMap (t : K) : MapRows (shear t) where
  row := shearRow t
  label := fun _ => Equiv.refl _
  iso := by
    intro v w
    simp only [pair,shear,map_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [show conj (q t i)*conj (v i)*(q t i*w i) =
      conj (q t i)*q t i*(conj (v i)*w i) by ring,conj_q,one_mul]
  action := by
    rintro (_|a) x
    · refine ⟨1,by norm_num,fun v i => ?_⟩
      change op none x (shear t v) i = _
      simp only [vertical,shear,Complex.ofReal_one]
      ring
    obtain ⟨s,hs,e⟩ := sign_phase (a:=q (a+t) x * q t x) (b:=q a x)
      (by rw [mul_pow,q_sq,q_sq,q_sq,add_mul,add_mul,c_add,Complex.ofReal_mul,mul_assoc,
              ←Complex.ofReal_mul,c_mul,Complex.ofReal_one,mul_one])
    refine ⟨s,hs,fun v i => ?_⟩
    change op (some (a+t)) x (shear t v) i = _
    simp only [finite_row,shear,q_add t i x,add_mul,c_add,Complex.ofReal_mul]
    rw [show t*i*x = t*x*i by ring]
    calc
      _ = q (a+t) x * q t x * ((c (t*x*i):ℂ)*c (t*x*i)) *
         ((c (a*x*i) : ℂ) * q t i * v (i+x)) := by ring
      _ = _ := by rw [e,←Complex.ofReal_mul,c_mul,Complex.ofReal_one];ring

def rot (v : Vec K) (i : K) := fourier v i / (Real.sqrt (dim K) : ℂ)

variable [DecidableEq K]
theorem rot_iso (v w : Vec K) : pair (rot v) (rot w) = pair v w := by
  have h (i : K) : conj (fourier v i) = fourier (fun j => conj (v j)) i := by
    simp [fourier]
  simp only [pair,rot,map_div₀,h,Complex.conj_ofReal,div_mul_div_comm,←sum_div]
  rw [fourier_dot,←sq,←Complex.ofReal_pow,Real.sq_sqrt (dim_pos K).le,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (dim_ne K))]

def swapRow : Rows K → Rows K
  | none => some 0
  | some t => if t = 0 then none else some t⁻¹

def swapPerm : Equiv.Perm (Rows K) where
  toFun := swapRow
  invFun := swapRow
  left_inv := by
    rintro (_|t)
    · simp [swapRow]
    by_cases h : t = 0 <;> simp [swapRow,h]
  right_inv := by
    rintro (_|t)
    · simp [swapRow]
    by_cases h : t = 0 <;> simp [swapRow,h]

def swapLabel : Rows K → Equiv.Perm K
  | none => Equiv.refl _
  | some t => if h : t = 0 then Equiv.refl _ else Equiv.mulLeft₀ t h

omit [Fintype K] [System K] in
lemma swap_key (a : Rows K) (x : K) :
    disp (swapRow a) (swapLabel a x) = freq a x ∧
    freq (swapRow a) (swapLabel a x) = disp a x := by
  cases a with
  | none => simp [swapRow,swapLabel,disp,freq]
  | some a =>
    by_cases h : a = 0 <;> simp [swapRow,swapLabel,disp,freq,h]

omit [DecidableEq K] in
lemma rot_op (a : Rows K) (x : K) (v : Vec K) (i : K) :
    rot (op a x v) i = phase a x * c (freq a x * disp a x) *
      c (disp a x * i) * rot v (i+freq a x) := by
  have e : fourier (op a x v) i =
      phase a x * fourier (fun j => v (j+disp a x)) (i+freq a x) := by
    simp only [fourier,op,add_mul,c_add,Complex.ofReal_mul,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  unfold rot
  rw [e,fourier_shift,add_mul,c_add,Complex.ofReal_mul,mul_comm i]
  ring

def rotMap : MapRows (rot (K:=K)) where
  row := swapPerm
  label := swapLabel
  iso := rot_iso
  action := by
    intro a x
    obtain ⟨i,j⟩ := swap_key a x
    have A : phase (swapRow a) (swapLabel a x) ^ 2 =
        (phase a x * c (freq a x * disp a x)) ^ 2 := by
      rw [phase_sq,i,j,mul_pow,← Complex.ofReal_pow,c_sq,phase_sq,mul_comm (disp a x)]
      simp
    obtain ⟨s,hs,e⟩ := sign_phase A
    refine ⟨s,hs,fun v k => ?_⟩
    change op (swapRow a) _ _ _ = _
    rw [rot_op,op,e,i,j]
    ring

def chart (v : Vec K) : Rows K → Vec K
  | none => v
  | some t => rot (shear t v)

theorem verticalize (v : Vec K) (b : Rows K) :
    localD v b = localD (chart v b) none ∧ localG v b = localG (chart v b) none := by
  cases b with
  | none => exact ⟨rfl,rfl⟩
  | some t =>
    have h := (shearMap t).covariant v (some t)
    have e : (shearMap t).row (some t) = some 0 := by
      change some (t+t) = some 0
      rw [twice]
    rw [e] at h
    have g := rotMap.covariant (shear t v) (some 0)
    have r : rotMap.row (some (0:K)) = none := by
      change swapRow (some (0 : K)) = none
      simp [swapRow]
    rw [r] at g
    exact ⟨(g.1.trans h.1).symm,(g.2.trans h.2).symm⟩

end Spread
