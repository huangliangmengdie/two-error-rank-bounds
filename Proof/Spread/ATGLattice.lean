module

public import Spread.ATGMinor

/-! A divisibility witness for each minor after clearing denominators.
No separation between the sizes of the two errors is assumed. -/
@[expose] public section
noncomputable section
namespace Spread.ATG
open Matrix Finset Module
open scoped Matrix
variable {I J : Type}

def cast (Z : Matrix I J ℤ) : Matrix I J ℝ := Z.map (Int.castRingHom ℝ)

def approx (b q : ℕ) (Z G : Matrix I J ℤ) : Matrix I J ℝ :=
  (2^b : ℝ)⁻¹ • cast Z + (2^q : ℝ) • cast G

lemma approx_select {K L : Type} (b q : ℕ) (Z G : Matrix I J ℤ) (r : K → I) (c : L → J) :
    (approx b q Z G).submatrix r c = approx b q (Z.submatrix r c) (G.submatrix r c) := rfl

variable [Fintype I] [DecidableEq I]

lemma det_cast (A : Matrix I I ℤ) : (cast A).det = (A.det:ℝ) :=
  ((Int.castRingHom ℝ).map_det A).symm

lemma row_bound (s : Finset I) (Z Y : Matrix I I ℤ)
    (h : (Matrix.of (s.piecewise Z Y)).det ≠ 0) : s.card ≤ (cast Z).rank := by
  have g : (cast (Matrix.of (s.piecewise Z Y))).det ≠ 0 := by rw [det_cast];exact_mod_cast h
  have t := (linearIndependent_rows_of_det_ne_zero g).comp (fun i : ↥s => i.val)
    Subtype.val_injective
  rw [←Fintype.card_coe,←finrank_span_eq_card t,rank_eq_finrank_span_row]
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨i.val,by funext j;simp [cast,Function.comp,Finset.piecewise,i.property]⟩

lemma mixed (s : Finset I) (Z Y : Matrix I I ℤ) (m : ℤ) :
    detRowAlternating (s.piecewise Z (m • Y)) =
      m^sᶜ.card * (Matrix.of (s.piecewise Z Y)).det := by
  let f (i : I) := if i ∈ sᶜ then m else 1
  have a : s.piecewise Z (m • Y) = fun i => f i • s.piecewise Z Y i := by
    funext i j
    by_cases h : i ∈ s <;> simp [Finset.piecewise,f,h]
  have b : ∏ i, f i = m^sᶜ.card := by
    unfold f
    rw [Finset.prod_ite_mem _ _ (fun _ => m),univ_inter,prod_const]
  rw [a,AlternatingMap.map_smul_univ,b]
  rfl

lemma det_divisible (Z G : Matrix I I ℤ) (m : ℤ) :
    m^Fintype.card I ∣ m^(cast Z).rank * (Z + m • G).det := by
  have x : (Z + m • G).det =
      ∑ s : Finset I, detRowAlternating (s.piecewise Z (m • G)) := by
    exact detRowAlternating.map_add_univ Z (m • G)
  rw [x,mul_sum]
  refine Finset.dvd_sum fun s _ => ?_
  rw [mixed,←mul_assoc,←pow_add]
  by_cases e : (Matrix.of (s.piecewise Z G)).det = 0
  · simp [e]
  apply dvd_mul_of_dvd_left
  apply pow_dvd_pow
  rw [card_compl]
  have h := row_bound s Z G e
  omega

theorem scaled (b q : ℕ) (Z G : Matrix I I ℤ) :
    ((Z + (2^(b+q):ℤ) • G).det:ℝ) =
      (2^b:ℝ)^Fintype.card I * (approx b q Z G).det := by
  rw [←det_cast,←det_smul]
  congr 1
  ext i j
  simp only [cast,approx,Matrix.map_apply,Int.coe_castRingHom,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,pow_add]
  field_simp

theorem norm_lower (b q : ℕ) (Z G : Matrix I I ℤ) (h : (approx b q Z G).det ≠ 0) :
    (2^(b+q):ℝ)^Fintype.card I ≤
      (2^(b+q):ℝ)^(cast Z).rank * ((2^b:ℝ)^Fintype.card I * |(approx b q Z G).det|) := by
  have d : (Z + (2^(b+q):ℤ) • G).det ≠ 0 := by
    intro e
    have g := scaled b q Z G
    rw [e,Int.cast_zero] at g
    exact mul_ne_zero (by positivity) h g.symm
  have e := Int.le_of_dvd (abs_pos.mpr (mul_ne_zero
    (show ((2^(b+q):ℤ)^(cast Z).rank) ≠ 0 by positivity) d))
    ((dvd_abs _ _).mpr (det_divisible Z G (2^(b+q))))
  have g := Int.cast_le (R:=ℝ) |>.mpr e
  rw [Int.cast_abs,Int.cast_mul,scaled b q Z G] at g
  push_cast at g
  rw [abs_mul,abs_of_pos (by positivity),abs_mul,abs_of_pos (by positivity)] at g
  exact g

end Spread.ATG
