module

public import Spread.ATGFibres
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Uniform inputs to a deterministic finite map need not give
uniform outputs. Natural logarithms are used in the finite-block
inequalities so that exp(H) is the effective number of outputs. -/
@[expose] public section
noncomputable section
namespace Spread.ATG
open Finset
variable {I J : Type} [Fintype I] [Fintype J]

def avg (f : J → ℝ) := (∑ j, f j) / Fintype.card J

lemma avg_mono {f g : J → ℝ} (h : ∀ j, f j ≤ g j) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun _ _ => h _) (Nat.cast_nonneg _)

lemma avg_mul (a : ℝ) (f : J → ℝ) : avg (fun j => a*f j) = a * avg f := by
  rw [avg,avg,←mul_sum,mul_div_assoc]

lemma avg_add (f g : J → ℝ) : avg (fun j => f j+g j) = avg f + avg g := by
  rw [avg,avg,avg,sum_add_distrib,add_div]

lemma avg_sub (f g : J → ℝ) : avg (fun j => f j-g j) = avg f - avg g := by
  rw [avg,avg,avg,sum_sub_distrib,sub_div]

lemma avg_const [Nonempty J] (a : ℝ) : avg (fun _ : J => a) = a := by
  have h : (Fintype.card J:ℝ) ≠ 0 := by positivity
  rw [avg,sum_const,card_univ,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ h]

lemma avg_sum (f : I → J → ℝ) : avg (fun j => ∑ i, f i j) = ∑ i, avg (f i) := by
  simp only [avg,←sum_div]
  rw [sum_comm]

abbrev Word (n : ℕ) (I : Type) := Fin n → I

def copies (n : ℕ) (f : J → I) (x : Word n J) : Word n I := fun i => f (x i)

lemma independent (n : ℕ) (a : Fin n → J → ℝ) :
    avg (fun x : Word n J => ∏ i, a i (x i)) = ∏ i, avg (a i) := by
  simp only [avg,←Fintype.prod_sum,Finset.prod_div_distrib,prod_const,card_univ,
    Word,Fintype.card_fun,Nat.cast_pow]

lemma avg_single [Nonempty J] {n : ℕ} (i : Fin n) (f : J → ℝ) :
    avg (fun x : Word n J => f (x i)) = avg f := by
  have e := independent n (fun j x => if j=i then f x else 1)
  have h (j : Fin n) : avg (fun x => if j=i then f x else 1) =
      if j=i then avg f else 1 := by
    by_cases a : j=i <;> simp only [a,ite_true,ite_false,avg_const]
  simpa only [h,Fintype.prod_ite_eq'] using e

lemma avg_cross {n : ℕ} {i j : Fin n} (h : i≠j)
    (f : J → ℝ) (hf : avg f = 0) :
    avg (fun x : Word n J => f (x i)*f (x j)) = 0 := by
  have e := independent n (fun k x =>
    (if k=i then f x else 1)*(if k=j then f x else 1))
  simp only [prod_mul_distrib,Fintype.prod_ite_eq'] at e
  rw [e]
  exact prod_eq_zero (mem_univ i) (by simpa [h] using hf)

def fluct (n : ℕ) (f : J → ℝ) (x : Word n J) := ∑ i, f (x i)

lemma variance_sum [Nonempty J] (n : ℕ) (f : J → ℝ) (hf : avg f = 0) :
    avg (fun x => fluct n f x ^ 2) = n * avg (fun j => f j ^ 2) := by
  have e (i j : Fin n) : avg (fun x : Word n J => f (x i)*f (x j)) =
      if j=i then avg (fun a => f a^2) else 0 := by
    by_cases h : i=j
    · subst j
      simp only [ite_true]
      simpa only [pow_two] using avg_single i (fun a => f a*f a)
    rw [ite_eq_right (Ne.symm h),avg_cross h f hf]
  simp only [fluct,pow_two]
  simp only [sum_mul]
  simp only [mul_sum]
  rw [avg_sum (fun i (x : Word n J) => ∑ j, f (x i)*f (x j))]
  have r (i : Fin n) :
      avg (fun x : Word n J => ∑ j, f (x i)*f (x j)) = avg (fun a => f a^2) := by
    rw [avg_sum (fun j (x : Word n J) => f (x i)*f (x j))]
    simp only [e,Fintype.sum_ite_eq']
  simp only [r,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,pow_two]

variable [DecidableEq I]
def mass (f : J → I) (i : I) := avg (fun x => if f x = i then 1 else 0)

omit [Fintype I] in
lemma mass_eq (f : J → I) (i : I) :
    mass f i = ((univ.filter fun x => f x=i).card:ℝ) / Fintype.card J := by
  simp only [mass,avg,sum_boole]

omit [Fintype I] in
lemma mass_pos [Nonempty J] (f : J → I) (j : J) : 0 < mass f (f j) := by
  rw [mass_eq]
  have h : 0 < (univ.filter fun x => f x=f j).card :=
    card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  positivity

omit [Fintype I] in
lemma mass_nonneg (f : J → I) (i : I) : 0 ≤ mass f i := by rw [mass_eq];positivity

lemma regroup (f : J → I) (t : I → ℝ) :
    avg (fun j => t (f j)) = ∑ i, mass f i * t i := by
  simp only [mass,avg,div_mul_eq_mul_div,←sum_div,sum_mul,ite_mul,one_mul,zero_mul]
  congr 1
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun i j => if f j = i then t i else 0)]
  simp

lemma mass_sum [Nonempty J] (f : J → I) : ∑ i, mass f i = 1 := by
  simpa [avg_const] using (regroup f (fun _ => 1)).symm

omit [Fintype I] in
lemma mass_prod (n : ℕ) (f : J → I) (y : Word n I) :
    mass (copies n f) y = ∏ i, mass f (y i) := by
  have h (x : Word n J) : (if copies n f x=y then (1:ℝ) else 0) =
      ∏ i, if f (x i)=y i then 1 else 0 := by
    rw [prod_boole]
    simp only [copies,funext_iff,mem_univ,forall_true_left]
  simp only [mass,h]
  exact independent n (fun i a => if f a=y i then 1 else 0)

def info (f : J → I) (j : J) := -Real.log (mass f (f j))
def entropy (f : J → I) := avg (info f)
def centered (f : J → I) (j : J) := info f j - entropy f
def dispersion (f : J → I) := avg (fun j => (centered f j)^2)

theorem shannon (f : J → I) :
    entropy f = ∑ i, mass f i * (-Real.log (mass f i)) :=
  regroup f (fun i => -Real.log (mass f i))

omit [Fintype I] in
lemma info_sum [Nonempty J] (n : ℕ) (f : J → I) (x : Word n J) :
    info (copies n f) x = fluct n (centered f) x + n*entropy f := by
  have e (i : Fin n) (_ : i ∈ univ) : mass f (copies n f x i) ≠ 0 :=
    (mass_pos f _).ne'
  rw [info,mass_prod,Real.log_prod e]
  simp only [info,fluct,centered,sum_sub_distrib,sum_neg_distrib,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,copies]
  ring

omit [Fintype I] in
lemma fluctuation [Nonempty J] (n : ℕ) (f : J → I) :
    avg (fun x => fluct n (centered f) x ^ 2) = n * dispersion f := by
  apply variance_sum
  rw [show centered f = (fun j => info f j - entropy f) from rfl,avg_sub,avg_const]
  exact sub_self _

end Spread.ATG
