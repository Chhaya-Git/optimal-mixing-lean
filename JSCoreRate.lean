module
public import Split150

@[expose] public section

/-! Penalising uneven classes and small pools using endpoint probabilities.
A directed pool here counts only edges whose first end has the specified colour. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107.JSCore
open Real Finset MatchBF50
set_option maxHeartbeats 2500000

variable {q : ℕ} {p : Fin q → ℝ} {a : ℝ}

def balanced (a : ℝ) (p : Fin q → ℝ) : Prop :=
  ∀ i, |p i - 1/(q:ℝ)| ≤ a/2/q

def penalty (q : ℕ) (a : ℝ) := a^2 / (32*(q:ℝ)^2)

def base (q : ℕ) (a : ℝ) := (1-1/(q:ℝ)) * exp (-penalty q a)

theorem mass_split (hp : DrawO50.Law p) (hq : 0 < q) :
    MatchBF50.total (· ≠ ·) p + ∑ i, (p i - 1/(q:ℝ))^2 = 1-1/(q:ℝ) := by
  have h : MatchBF50.total (· ≠ ·) p + (∑ i : Fin q, (p i)^2) = 1 := by
    unfold MatchBF50.total
    rw [Fintype.sum_prod_type,←sum_add_distrib]
    refine (sum_congr rfl (g:=p) ?_).trans hp.2
    intro i _
    calc
      _ = ∑ j, p i * p j := by
        rw [←sum_erase_add _ _ (mem_univ i),←sum_erase_add _ (fun j => p i*p j) (mem_univ i)]
        simp only [ne_eq,not_true_eq_false,↓reduceIte,add_zero,sq]
        exact congrArg (· + p i * p i) (sum_congr rfl (fun j hj =>
          ite_eq_left (mem_erase.mp hj).1.symm))
      _ = p i := by rw [←mul_sum,hp.2,mul_one]
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,←sum_mul,←mul_sum,hp.2,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have he : (q:ℝ)*(1/(q:ℝ))^2 = 1/(q:ℝ) := by field_simp
  linarith only [h,he]

theorem uneven (hp : DrawO50.Law p) (hq : 2 ≤ q) (ha : 0 ≤ a)
    (hb : ¬ balanced a p) : MatchBF50.total (· ≠ ·) p ≤ base q a := by
  have h2 : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hq' : 0 < (q:ℝ) := by linarith
  have hb₀ : 0 ≤ 1-1/(q:ℝ) := sub_nonneg.mpr ((div_le_one hq').mpr (by linarith))
  obtain ⟨i,hi⟩ := not_forall.mp hb
  have hv := pow_le_pow_left₀ (show 0 ≤ a/2/(q:ℝ) by positivity) (not_le.mp hi).le 2
  rw [sq_abs] at hv
  have hh := single_le_sum (s:=univ) (f:=fun j => (p j - 1/(q:ℝ))^2)
    (fun j _ => sq_nonneg _) (mem_univ i)
  have ht : penalty q a ≤ (a / 2 / (q:ℝ))^2 := by
    unfold penalty
    field_simp
    nlinarith [sq_nonneg a]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp (-penalty q a)) hb₀)
  have hn : 0 ≤ penalty q a := by unfold penalty; positivity
  linarith only [mass_split hp (by omega),hv,hh,ht,
    mul_nonneg (show 0 ≤ 1/(q:ℝ) by positivity) hn]

def θ (a : ℝ) := a/4
def cap (a : ℝ) (x : ℝ) (q : ℕ) := (1-a)*x/q

theorem tilt (hp : DrawO50.Law p) (hq : 2 ≤ q) (ha : 0 ≤ a) (hu : a ≤ 1)
    (hb : balanced a p) (i j : Fin q) :
    (MatchBF50.total (· ≠ ·) p - p i * p j * (1-exp (-θ a))) * exp (θ a * cap a (p i) q)
      ≤ base q a := by
  have h2 : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hq' : 0 < (q:ℝ) := by linarith
  have hb₀ : 0 ≤ 1-1/(q:ℝ) := sub_nonneg.mpr ((div_le_one hq').mpr (by linarith))
  have hv (k : Fin q) : (1-a/2)/(q:ℝ) ≤ p k := by
    have hx := (abs_le.mp (hb k)).1
    rw [sub_div]
    linarith only [hx]
  have ht : 0 ≤ θ a := by unfold θ; positivity
  have h₁ : θ a*(1-θ a) ≤ 1-exp (-θ a) := by
    rw [exp_neg,le_sub_comm,inv_le_iff_one_le_mul₀ (exp_pos _)]
    have hh := add_one_le_exp (θ a)
    have hn : 0 ≤ 1-θ a*(1-θ a) := by nlinarith [sq_nonneg (θ a - 1/2)]
    nlinarith only [mul_le_mul_of_nonneg_right hh hn, pow_nonneg ht 3]
  have h₂ : (1-a)*θ a + a^2/16 ≤ (1-a/2)*(θ a*(1-θ a)) := by
    unfold θ
    linarith only [pow_nonneg ha 3]
  have h₃ : ((1-a)*θ a + a^2/16) / (q:ℝ) ≤ p j * (1-exp (-θ a)) := by
    refine (div_le_div_of_nonneg_right h₂ hq'.le).trans ?_
    rw [mul_div_right_comm]
    exact mul_le_mul (hv j) h₁ (mul_nonneg ht (by unfold θ; linarith)) (hp.1 j)
  have hi : 1/(2*(q:ℝ)) ≤ p i := by
    refine le_trans ?_ (hv i)
    field_simp
    linarith only [hu]
  have hs : θ a * cap a (p i) q + penalty q a ≤ p i * p j * (1-exp (-θ a)) := by
    unfold cap penalty
    have hh := mul_le_mul_of_nonneg_left h₃ (hp.1 i)
    have hh' := mul_le_mul_of_nonneg_right hi (show 0 ≤ a^2/(16*(q:ℝ)) by positivity)
    field_simp at hh hh' ⊢
    linarith only [mul_le_mul_of_nonneg_right hh hq'.le,hh']
  rw [base, ← le_div_iff₀ (exp_pos _), mul_div_assoc, ← exp_sub]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) hb₀)
  have hn : 0 ≤ θ a * cap a (p i) q + penalty q a := by
    have := hp.1 i
    have : 0 ≤ 1-a := by linarith
    unfold cap penalty
    positivity
  linarith only [(distinct148 hp (by omega)).2,hs,
    mul_nonneg (show 0 ≤ 1/(q:ℝ) by positivity) hn]

end PaperB.Overlap107.JSCore
#print axioms PaperB.Overlap107.JSCore.uneven
#print axioms PaperB.Overlap107.JSCore.tilt
