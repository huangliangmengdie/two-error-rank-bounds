module

public import Spread.BinaryTrace

/-! Binary Kloosterman sums. We give an elementary proof of the first
Helleseth--Zinoviev identity by permuting the elements of trace one. -/
@[expose] public section
noncomputable section
namespace Spread.NT
open Finset

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [System K]

/-- The zero element is excluded, in particular the value at 0 is -1. -/
def kl (a : K) := ∑ x ∈ nz K, c (x+a/x)

@[simp] lemma kl_zero : kl (0:K) = -1 := by simp [kl,nz_char]

lemma kl_scaled {a b : K} (ha : a ≠ 0) :
    ∑ x ∈ nz K, c (a*x+b/x) = kl (a*b) := by
  unfold kl
  rw [←scale_nz ha (fun x => c (x+a*b/x))]
  refine sum_congr rfl fun x hx => ?_
  rw [mul_div_mul_left _ _ ha]

lemma kl_any (a b : K) : ∑ x ∈ nz K, c (a*x+b/x) =
    kl (a*b) + if a=0 ∧ b=0 then dim K else 0 := by
  by_cases ha : a=0
  · subst a
    by_cases hb : b=0
    · subst b; simp only [zero_mul,zero_div,add_zero,c_zero,kl_zero,and_self,ite_true,nz_const];ring
    simp only [zero_mul,zero_add,kl_zero,hb,and_false,ite_false,add_zero]
    rw [div_nz hb c,nz_char]
  simp [ha,kl_scaled ha]

variable [Canonical K]

@[simp] lemma kl_sq (a : K) : kl (a^2) = kl a := by
  unfold kl
  rw [←sq_nz (fun x => c (x+a^2/x))]
  simp only [←div_pow,← CharTwo.add_sq,frob]

def hzMap (y : K) := y + y⁻¹ + (y⁻¹)^2

omit [DecidableEq K] [Fintype K] in
lemma hz_trace (y : K) : c (hzMap y) = c y := by
  rw [hzMap,c_add,c_add,frob,mul_assoc,c_mul,mul_one]

omit [Canonical K] [DecidableEq K] [Fintype K] in
lemma neq_zero {y : K} (hy : c y = -1) : y ≠ 0 := by
  rintro rfl; rw [c_zero] at hy;norm_num at hy

omit [DecidableEq K] [Fintype K] in
lemma hz_inj {y z : K} (hy : c y = -1) (hz : c z = -1)
    (e : hzMap y = hzMap z) : y=z := by
  have y0 := neq_zero hy
  have z0 := neq_zero hz
  by_contra h
  have p : (y+z)*(y^2*z^2+(y+1)*z+y) = 0 := by
    calc
      _ = (hzMap y + hzMap z) * (y^2*z^2) := by
        unfold hzMap
        field_simp
        bin_ring
      _ = _ := by rw [e,twice,zero_mul]
  have t := (mul_eq_zero.mp p).resolve_left (mt add_iff.mp h)
  by_cases hy1 : y=1
  · subst y
    rw [one_pow,one_mul,twice,zero_mul,add_zero,add_iff,sq_eq_one_iff,CharTwo.neg_eq,
      or_self] at t
    exact h t.symm
  have h1 : y+1 ≠ 0 := mt add_iff.mp hy1
  let u := y^2*z/(y+1)
  have b : (u^2+u)+y^3/(y+1)^2 = 0 := by
    calc
      _ = y^2/(y+1)^2 * (y^2*z^2+(y+1)*z+y) := by
        unfold u
        field_simp
      _ = _ := by rw [t,mul_zero]
  have a : y^3/(y+1)^2 = y + (((y+1)⁻¹)^2+(y+1)⁻¹) := by
    field_simp
    bin_ring
  have r := AS_char u
  rw [add_iff.mp b,a,c_add,AS_char,hy] at r
  norm_num at r

def minusSet (K : Type) [Field K] [Fintype K] [System K] : Finset K := by
  classical
  exact univ.filter (fun y => c y = -1)

omit [DecidableEq K] [Canonical K] in
lemma minus_mem {x : K} : x ∈ minusSet K ↔ c x = -1 := by
  classical
  simp [minusSet]

omit [DecidableEq K] in
lemma hz_perm (f : K → ℝ) : ∑ y ∈ minusSet K, f (hzMap y) =
    ∑ y ∈ minusSet K, f y := by
  have hi : Set.InjOn hzMap (↑(minusSet K) : Set K) :=
    fun _ hy _ hz => hz_inj (minus_mem.mp hy) (minus_mem.mp hz)
  have hm : Set.MapsTo hzMap (↑(minusSet K) : Set K) (↑(minusSet K) : Set K) := by
    intro x hx
    exact minus_mem.mpr ((hz_trace x).trans (minus_mem.mp hx))
  exact sum_nbij hzMap (fun _ => @hm _) hi
    (((minusSet K).finite_toSet.injOn_iff_bijOn_of_mapsTo hm).mp hi).surjOn
      (by intros;rfl)

omit [Canonical K] in
lemma minus_cancel {k : K} (hk : k ∈ good K) :
    ∑ y ∈ minusSet K, c (k*y) = 0 := by
  classical
  have h0 := (mem_good.mp hk).1
  have h1 := (mem_good.mp (plus_good hk)).1
  have e (y : K) : (if c y = -1 then c (k*y) else 0) =
      (c (k*y) - c ((k+1)*y))/2 := by
    rw [add_mul,one_mul,c_add]
    rcases sign y with h|h <;> norm_num [h]
  rw [minusSet,sum_filter]
  simp_rw [e,←sum_div,sum_sub_distrib,c_sum,ite_eq_right h0,ite_eq_right h1]
  norm_num

lemma hz_repr {k : K} (hk : k ∈ good K) :
    kl (k^3*(k+1)) = ∑ y ∈ nz K, c (k * hzMap y) := by
  have k0 := (mem_good.mp hk).1
  have k1 := (mem_good.mp (plus_good hk)).1
  have nh := mul_ne_zero k0 k1
  unfold kl
  rw [←div_nz nh (fun x => c (x+k^3*(k+1)/x)),
    ←sq_nz (fun x => c (k*(k+1)/x+k^3*(k+1)/(k*(k+1)/x)))]
  refine sum_congr rfl fun y hy => ?_
  have y0 := mem_nz.mp hy
  rw [show k*(k+1)/y^2+k^3*(k+1)/(k*(k+1)/y^2) =
      (k*(y+y⁻¹))^2 + k*(y⁻¹)^2 by field_simp;bin_ring,c_add,frob,
      hzMap,mul_add k (y+y⁻¹),c_add]

/-- The Helleseth--Zinoviev identity, with the zero cases included. -/
theorem hz (k : K) : kl (k^3*(k+1)) = kl (k*(k+1)^3) := by
  classical
  by_cases h : k ∈ good K
  · have h' := plus_good h
    have p := hz_repr h'
    rw [add_twice,mul_comm ((k+1)^3)] at p
    rw [hz_repr h,p]
    have d (y : K) : c (k*hzMap y) - c ((k+1)*hzMap y) =
        2 * if c y = -1 then c (k*hzMap y) else 0 := by
      rw [add_mul,one_mul,c_add,hz_trace]
      rcases sign y with a|a <;> norm_num [a]; ring
    apply sub_eq_zero.mp
    rw [←sum_sub_distrib,nz_sum _ (by simp [hzMap])]
    simp_rw [d,←mul_sum,←sum_filter]
    change 2 * (∑ y ∈ minusSet K, c (k*hzMap y)) = 0
    rw [hz_perm (fun y => c (k*y)),minus_cancel h,mul_zero]
  simp only [mem_good,not_and,not_not] at h
  by_cases hk : k=0
  · simp [hk]
  simp [h hk]

end Spread.NT
