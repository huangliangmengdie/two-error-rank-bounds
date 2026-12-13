module

public import Spread.ATGFibres
public import Spread.Helleseth
public import Spread.Transform

/-! The actual product grouping in the Pauli-spread identity is an
incidence matrix. Its row sizes are binary Kloosterman expressions. -/
@[expose] public section
noncomputable section
namespace Spread.ATG
open Matrix Finset NT
variable {K : Type} [Field K] [System K] [Fintype K] [DecidableEq K]

abbrev Active (K : Type) [Field K] [System K] := {i : K // active i}
abbrev Output (K : Type) [Field K] := {i : K // i ≠ 0}
instance (K : Type) [Field K] [System K] : DecidablePred (@active K _ _) :=
  fun x => inferInstanceAs (Decidable (c x = -1))

abbrev Source (K : Type) [Field K] [System K] := Active K × Active K

def groupByProduct (x : Source K) : Output K :=
  ⟨x.1.val*x.2.val,mul_ne_zero (active_ne x.1.property) (active_ne x.2.property)⟩

def transfer (K : Type) [Field K] [System K] [DecidableEq K] :
    Matrix (Output K) (Source K) ℝ := incidence groupByProduct

def readTile (f : K → K → ℝ) (x : Source K) := f x.1.val x.2.val

omit [DecidableEq K] in
lemma actsum (g : K → ℝ) :
    ∑ i : Active K, g i.val = ∑ i, if active i then g i else 0 := by
  rw [←sum_filter]
  exact (sum_subtype _ (by simp) g).symm

lemma actsize : 2 * (Fintype.card (Active K):ℝ) = dim K := by
  have h : ∑ x : K, c x = 0 := by simpa using c_sum (1:K)
  have e (x : K) : 2*(if active x then (1:ℝ) else 0) = 1-c x := by
    rcases sign x with w|w <;> norm_num [active,w]
  have u := actsum (K:=K) (fun _ => 1)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at u
  rw [u,mul_sum]
  simp only [e,sum_sub_distrib,h,sum_const,nsmul_eq_mul,card_univ,dim,mul_one,sub_zero]

omit [System K] in
lemma outsize : Fintype.card (Output K) = Fintype.card K - 1 := by
  have h : (univ.filter fun x : K => x≠0) = univ.erase 0 := by ext; simp
  rw [Fintype.card_subtype,h,card_erase_of_mem (mem_univ _),card_univ]

lemma grouped (w : Output K) (f : K → K → ℝ) :
    (transfer K *ᵥ readTile f) w =
      ∑ a, if active a ∧ active (w.val/a) then f a (w.val/a) else 0 := by
  have h (a : Active K) :
      ∑ b : Active K, transfer K w (a,b) * readTile f (a,b) =
        if active (w.val / a.val) then f a.val (w.val/a.val) else 0 := by
    have e (b : Active K) : transfer K w (a,b) * readTile f (a,b) =
        if b.val = w.val/a.val then f a.val b.val else 0 := by
      have t : w=groupByProduct (a,b) ↔ b.val=w.val/a.val := by
        rw [Subtype.ext_iff,eq_div_iff (active_ne a.property),mul_comm]
        exact eq_comm
      simp only [transfer,incidence,Matrix.of_apply,t,readTile,ite_mul,one_mul,zero_mul]
    simp_rw [e]
    rw [actsum (fun y => if y=w.val/a.val then f a.val y else 0)]
    have u (y : K) : (if active y then if y=w.val/a.val then f a.val y else 0 else 0) =
        if y=w.val/a.val then (if active y then f a.val y else 0) else 0 := by
      by_cases g : active y <;> simp [g]
    simp only [u,Fintype.sum_ite_eq']
  rw [Matrix.mulVec,dotProduct,Fintype.sum_prod_type]
  simp_rw [h]
  rw [actsum (fun x => if active (w.val/x) then f x (w.val/x) else 0)]
  simp only [ite_and]

def fibres (w : Output K) :=
  univ.filter fun p : Source K => groupByProduct p = w

theorem count (w : Output K) :
    4 * ((fibres w).card:ℝ) = dim K + 1 + kl w.val := by
  have z : ((fibres w).card:ℝ) = (transfer K *ᵥ readTile (fun _ _ => 1)) w := by
    simp only [Matrix.mulVec,dotProduct,transfer,incidence,Matrix.of_apply,readTile,mul_one,
      eq_comm (a:=w),sum_boole,fibres]
  have e (x : K) :
      4*(if active x ∧ active (w.val/x) then (1:ℝ) else 0) =
        1-c x-c (w.val/x)+c (x+w.val/x) := by
    rw [c_add]
    rcases sign x with a|a <;> rcases sign (w.val/x) with b|b <;> norm_num [active,a,b]
  have h : ((nz K).card:ℝ) = dim K-1 := by
    rw [nz,card_erase_of_mem (mem_univ _),card_univ,Nat.cast_sub (Fintype.card_pos),Nat.cast_one]
    rfl
  rw [z,grouped,←nz_sum _ (by norm_num [active]),mul_sum]
  simp only [e,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,h,
    div_nz w.property c,nz_char,kl]
  ring

theorem surjective : Function.Surjective (@groupByProduct K _ _) := by
  intro w
  have t : -(dim K-1) ≤ kl w.val := by
    have e : ((nz K).card:ℝ) = dim K-1 := by
      rw [nz,card_erase_of_mem (mem_univ _),card_univ,Nat.cast_sub Fintype.card_pos,Nat.cast_one]
      rfl
    have s : ∑ _x ∈ nz K, (-1:ℝ) = -(dim K-1) := by rw [sum_const,nsmul_eq_mul,e];ring
    rw [←s]
    exact sum_le_sum fun i _ => by rcases sign (i+w.val/i) with a|a <;> norm_num [a]
  have h : 0 < ((fibres w).card:ℝ) := by linarith only [t,count w]
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (fibres w).card by exact_mod_cast h)
  exact ⟨x,(mem_filter.mp hx).2⟩

theorem full : (transfer K).rank = Fintype.card K - 1 := by
  rw [←outsize]
  apply le_antisymm (rank_le_card_height _)
  choose j hj using (surjective (K:=K))
  have e : (transfer K).submatrix id j = 1 := by
    ext i k
    simp [transfer,incidence,hj,Matrix.one_apply]
  have h := rank_submatrix_le (transfer K) id j
  rwa [e,rank_one] at h

theorem action (v : Vec K) (k : K) (w : Output K) :
    (transfer K *ᵥ readTile (tile v k)) w = ∑ a, tile v k a (w.val/a) := by
  rw [grouped]
  refine sum_congr rfl fun a _ => ?_
  by_cases x : active a
  · by_cases y : active (w.val/a)
    · rw [ite_eq_left ⟨x,y⟩]
    rw [ite_eq_right (fun h => y h.2),tile_vanish v y]
  rw [ite_eq_right (fun h => x h.1),tile_symm,tile_vanish v x]

theorem folded_eq (v : Vec K) (k : K) :
    folded (tile v k) = ∑ w, (transfer K *ᵥ readTile (tile v k)) w ^ 2 := by
  simp_rw [action]
  rw [folded,split_zero]
  have z : ¬active (0:K) := by norm_num [active]
  simp only [zero_div,tile_vanish v z,sum_const_zero,zero_pow (by decide : (2:ℕ)≠0),zero_add]
  exact sum_subtype _ (fun _ => mem_nz) _

end Spread.ATG
