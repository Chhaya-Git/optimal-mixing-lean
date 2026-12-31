module
public import ScalarBG50

@[expose] public section

/-! Entropy bound for balanced overlap tables. -/
noncomputable section
open scoped Classical
open Finset Real HistBE50 ProjectBE50 ModeBE50
namespace PenaltyBG50
set_option maxHeartbeats 1900000
variable {V X Y I J : Type*} [Fintype V] [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {g : V → I} {f : I → ℕ} {n d m s t k : ℕ} {ℓ z a b c : ℝ}

open ScalarBG50 DrawO50

def spread (p : I × I → ℝ) := ∑ i, (p i-1/(Fintype.card I:ℝ)^2)^2

def entropy (p : I × I → ℝ) := -(∑ i, p i*log (p i))

def charge (k : ℕ) (ℓ : ℝ) := (9*ℓ/10)*(k:ℝ)

lemma radius (H : Scale k ℓ) : 0 < (k:ℝ) := by linarith [H.large,H.min]

lemma entry (H : Scale k ℓ) (ha : 0 ≤ a) (hk : a ≤ 1/(k:ℝ)) :
    charge k ℓ*(a-1/(k:ℝ)^2)^2 ≤ a*log a+a*log ((k:ℝ)^2)-a+1/(k:ℝ)^2 := by
  have hp := radius H
  have ht : a*(k:ℝ)^2 ≤ k := by
    have hs := (le_div_iff₀ hp).mp hk
    nlinarith [mul_le_mul_of_nonneg_right hs hp.le]
  have he : a*(k:ℝ)^2 * log (a*(k:ℝ)^2) = a*(k:ℝ)^2*(log a+log ((k:ℝ)^2)) := by
    by_cases h : a = 0
    · simp [h]
    rw [log_mul h (by positivity)]
  have hu := scalar H (by positivity) ht
  rw [he] at hu
  unfold charge
  field_simp
  linarith only [hu]

lemma nonneg (p : I × I → ℝ) : 0 ≤ spread p := sum_nonneg (fun _ _ => sq_nonneg _)

lemma evaluate (p : I × I → ℝ) (hp : Law p) (hi : 0 < (Fintype.card I:ℝ)) :
    spread p = (∑ i, p i^2)-1/(Fintype.card I:ℝ)^2 := by
  unfold spread
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,hp.total,
    sum_const,card_univ,Fintype.card_prod,Nat.cast_mul,nsmul_eq_mul]
  field_simp
  ring

theorem bound (p : I × I → ℝ) (hp : Law p)
    (H : Scale (Fintype.card I) ℓ) (h : ∀ i, p i ≤ 1/(Fintype.card I:ℝ)) :
    entropy p ≤ log ((Fintype.card I:ℝ)^2)-charge (Fintype.card I) ℓ*spread p := by
  have hi := radius H
  have ht := sum_le_sum (s:=univ) (fun i _ => entry H (hp.nonneg i) (h i))
  rw [← mul_sum,sum_add_distrib,sum_sub_distrib,sum_add_distrib,← sum_mul,hp.total,
    sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,Nat.cast_mul] at ht
  have he : (Fintype.card I:ℝ)*Fintype.card I * (1/(Fintype.card I:ℝ)^2) = 1 := by
    field_simp
  rw [he] at ht
  unfold entropy spread
  linarith only [ht]

end PenaltyBG50
#print axioms PenaltyBG50.bound
