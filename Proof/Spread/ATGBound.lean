module

public import Spread.ATGDet

/-! Two-error rank bounds for identity blocks. The loss in the size
of the nonzero minor and the surviving energy are linked. Keeping that
link gives log₂(1+ε), including for fixed positive relative error.
The second estimate is uniform in ε and useful for unequal fibres. -/
@[expose] public section
noncomputable section
namespace Spread.ATG
open Matrix Finset Real
variable {I : Type} [Fintype I]

def price (b q : ℕ) := (q+(b:ℝ))*log 2

def floorCost (q : ℕ) := ((q:ℝ)-1)*log 2 + 1/4

lemma price_pos (b : ℕ) {q : ℕ} (hq : 1 ≤ q) : 0 < price b q :=
  mul_pos (by have : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
              positivity) (log_pos (by norm_num))

lemma floorCost_pos {q : ℕ} (hq : 1 ≤ q) : 0 < floorCost q :=
  add_pos_of_nonneg_of_pos (mul_nonneg
    (sub_nonneg.mpr (by exact_mod_cast hq)) (log_nonneg (by norm_num))) (by norm_num)

theorem uniform (b : ℕ) {q : ℕ} (hq : 1 ≤ q) (Z G : Matrix I I ℤ) :
    floorCost q * saving (approx b q Z G) ≤ price b q * (cast Z).rank := by
  have a := compare b q Z G (c:=2) (by norm_num)
  have e := energy_saving (approx b q Z G)
  have h : 0 ≤ ((q:ℝ)-1)*log 2 := mul_nonneg
    (sub_nonneg.mpr (by exact_mod_cast hq)) (log_nonneg (by norm_num))
  have s := mul_le_mul_of_nonneg_left (saving_le (approx b q Z G)) h
  unfold floorCost price
  dsimp only at a
  linarith only [a,s,e]

lemma energy_control (A : Matrix I I ℝ) {ε : ℝ} (he : 0 ≤ ε)
    (h : (1-ε^2)*A.rank ≤ saving A) :
    energy A ≤ (1+ε)^2*A.rank := by
  by_cases z : ε = 0
  · subst ε
    have e : saving A = A.rank := by linarith only [h,saving_le A]
    -- Use positive tangents approaching the equality case.
    have t : ∀ δ : ℝ, 0 < δ → energy A ≤ (1+δ)^2*A.rank := by
      intro δ hd
      have r := line_bound A (1+δ)
      unfold saving at e
      apply le_of_mul_le_mul_left _ hd
      have h0 := mul_nonneg (sq_nonneg δ) (Nat.cast_nonneg (α:=ℝ) A.rank)
      have h1 := mul_nonneg hd.le h0
      nlinarith only [r, e, congrArg (fun x : ℝ => δ*x) e, h0,h1]
    have g : Continuous (fun δ : ℝ => (1+δ)^2*(A.rank:ℝ)) := by fun_prop
    exact le_of_tendsto_of_tendsto tendsto_const_nhds
      (g.continuousWithinAt (s:=Set.Ioi 0) (x:=0)) (Filter.eventually_of_mem self_mem_nhdsWithin t)
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne he (Ne.symm z))
  have a := line_bound A (1+ε)
  have r := mul_le_mul_of_nonneg_left h (show 0 ≤ 1+ε by linarith)
  unfold saving at r
  linarith only [a,r]

variable [DecidableEq I]

def loss (A : Matrix I I ℝ) := energy (1-A)

lemma saving_eq (A : Matrix I I ℝ) : saving A = Fintype.card I - loss A := by
  have a : loss A = Fintype.card I - 2*A.trace + energy A := by
    have d (j : I) : (∑ i, ((1-A) i j)^2) = 1 - 2*A j j + ∑ i, A i j ^ 2 := by
      have e (i : I) : ((1-A) i j)^2 =
          (if i=j then 1-2*A j j else 0) + (A i j)^2 := by
        by_cases h : i=j
        · subst i;rw [Matrix.sub_apply,Matrix.one_apply_eq,ite_eq_left rfl];ring
        rw [Matrix.sub_apply,Matrix.one_apply_ne h,ite_eq_right h];ring
      simp only [e,sum_add_distrib,Fintype.sum_ite_eq']
    simp only [loss,energy,d,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,
      nsmul_eq_mul,mul_one,←mul_sum,trace,diag_apply]
  rw [a,saving]
  ring

theorem identity_bound (b : ℕ) {q : ℕ} (hq : 1 ≤ q) (Z G : Matrix I I ℤ)
    {ε : ℝ} (he : 0 ≤ ε) (h1 : ε < 1)
    (herr : loss (approx b q Z G) ≤ ε^2*Fintype.card I) :
    ((q:ℝ)*log 2 - log (1+ε)) * ((1-ε^2)*Fintype.card I) ≤
      price b q * (cast Z).rank := by
  let B := approx b q Z G
  have h : (1-ε^2)*Fintype.card I ≤ saving B := by
    rw [saving_eq];dsimp only [B];linarith only [herr]
  have hc : 0 < 1 + ε := by linarith
  have a : 0 ≤ 1-ε^2 := by nlinarith
  have t := mul_le_mul_of_nonneg_left
    (show (B.rank:ℝ) ≤ Fintype.card I by exact_mod_cast B.rank_le_card_height) a
  have e := energy_control B he (t.trans h)
  have w : energy B / (1+ε)^2 ≤ B.rank :=
    (div_le_iff₀ (pow_pos hc 2)).mpr (by rwa [mul_comm])
  have x : 0 ≤ (q:ℝ)*log 2 - log (1+ε) := by
    have s : 1 ≤ (q:ℝ) := by exact_mod_cast hq
    have y := log_le_log hc (show 1+ε ≤ 2 by linarith)
    nlinarith only [y,mul_le_mul_of_nonneg_right s (log_nonneg (by norm_num : (1:ℝ)≤2))]
  refine le_trans (mul_le_mul_of_nonneg_left (h.trans (saving_le B)) x) ?_
  have u := compare b q Z G hc
  dsimp only at u
  unfold price
  dsimp only [B] at *
  linarith only [u,w]

end Spread.ATG
