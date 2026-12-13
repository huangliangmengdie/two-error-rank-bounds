module

public import Spread.Domain

/-! In a binary field the nontrivial Frobenius-invariant additive
character is the sign of the absolute trace. A direct orthogonality proof
gives the number of roots of each Artin--Schreier equation. -/
@[expose] public section
noncomputable section
namespace Spread.NT
open Finset

class Canonical (K : Type) [Field K] [System K] : Prop where
  frob (u : K) : c (u^2) = c u

export Canonical (frob)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [System K] [Canonical K]

omit [DecidableEq K] [Fintype K] in
lemma AS_char (u : K) : c (u^2+u) = 1 := by rw [c_add,frob,c_mul]

/-- The indicator sum is valid even at a zero leading coefficient. -/
lemma quadratic (a b : K) :
    (∑ x : K, if a*x^2+x+b = 0 then (1:ℝ) else 0) =
      1 + c (a*b) - if a=0 then 1 else 0 := by
  have h (x : K) :
      dim K * (if a*x^2+x+b = 0 then (1:ℝ) else 0) =
      ∑ t : K, c ((a*x^2+x+b)*t) := by
    rw [c_sum]; split <;> simp
  obtain ⟨s,rfl⟩ := sq_bij.surjective a
  apply mul_left_cancel₀ (dim_ne K)
  rw [mul_sum]
  simp_rw [h]
  rw [sum_comm,←sq_sum (fun t => ∑ x, c ((s^2*x^2+x+b)*t))]
  have g (t x : K) : c ((s^2*x^2+x+b)*t^2) =
      c (b*t^2) * c ((s*t+t^2)*x) := by
    rw [show (s^2*x^2+x+b)*t^2 = b*t^2+((s*t*x)^2+t^2*x) by ring,
      c_add,c_add,frob,add_mul,c_add]
  simp_rw [g,←mul_sum,c_sum]
  have e (t : K) : c (b*t^2) * (if s*t+t^2 = 0 then dim K else 0) =
      (if t=0 then dim K else 0) +
        (if t=s then c (s^2*b)*dim K else 0) -
        (if t=s then (if s=0 then dim K else 0) else 0) := by
    rw [show s*t+t^2 = (s+t)*t by ring]
    by_cases ht : t=0
    · subst t
      by_cases hs : s=0
      · simp [hs]
      simp [Ne.symm hs]
    by_cases hs : t=s
    · subst t; simp [ht,mul_comm]
    simp [ht,hs,Ne.symm hs]
  simp_rw [e]
  rw [sum_sub_distrib,sum_add_distrib,Fintype.sum_ite_eq',Fintype.sum_ite_eq',
    Fintype.sum_ite_eq']
  by_cases hs : s=0 <;> simp [hs]; ring

lemma artin (b : K) :
    ∑ x : K, (if x^2+x = b then (1:ℝ) else 0) = 1 + c b := by
  simpa only [one_mul,add_iff,ite_eq_right one_ne_zero,sub_zero] using quadratic 1 b

lemma count_good (a b : K) :
    (∑ x ∈ good K, if a*x^2+x+b=0 then (1:ℝ) else 0) =
      1+c (a*b) - (if a=0 then 1 else 0) - (if b=0 then 1 else 0) -
        (if a+1=b then 1 else 0) := by
  have h := quadratic a b
  rw [split_good] at h
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,add_zero,
    zero_add,one_pow,mul_one,add_iff] at h
  simp only [add_iff]
  linarith

lemma sum_artin (f : K → ℝ) :
    ∑ x, f (x^2+x) = ∑ y, (1+c y) * f y := by
  simp_rw [←artin]
  simp only [sum_mul,ite_mul_off,one_mul]
  rw [sum_comm]
  simp

lemma sum_artinC (f : K → ℂ) :
    ∑ x, f (x^2+x) = ∑ y, (1+(c y:ℂ)) * f y := by
  apply Complex.ext <;>
    simp only [Complex.im_sum,Complex.re_sum,add_mul,one_mul,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero,add_zero]
  · simpa only [add_mul,one_mul] using sum_artin (fun y => (f y).re)
  · simpa only [add_mul,one_mul] using sum_artin (fun y => (f y).im)

lemma has_root {b : K} (hb : c b = 1) : ∃ x : K, x^2+x=b := by
  by_contra! h
  have e := artin b
  simp [h,hb] at e
  norm_num at e

lemma character_orbit (f : K → ℂ) :
    (∑ l ∈ good K, f (l/(l+1)^2)) =
      (∑ y, (1+(c y:ℂ)) * f y) - 2*f 0 := by
  rw [←sum_artinC,split_good]
  have h : (∑ l ∈ good K, f (l/(l+1)^2)) =
      ∑ x ∈ good K, f (x^2+x) := by
    rw [←inv_good (fun x => f (x^2+x)),←shift_good (fun x => f ((x⁻¹)^2+x⁻¹))]
    refine sum_congr rfl fun l hl => congrArg f ?_
    have hp := (mem_good.mp (plus_good hl)).1
    field_simp
    bin_ring
  rw [h]
  simp only [zero_pow (by decide : 2 ≠ 0),one_pow,twice]
  ring

end Spread.NT
