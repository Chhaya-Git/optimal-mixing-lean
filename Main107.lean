module
public import Keep107
public import RetainScale107
public import LocalScale107

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {τ θ g B r e f ℓ C M : ℝ} {Z : Cell q → ℝ}

theorem Profile.coarse_of_keep (D : Profile x P) (hq : (100:ℝ)^8 ≤ q) (hr : 300 ≤ r)
    (hd : (d:ℝ) = r*q) (hu : r ≤ 2*log q)
    (hdiag : ∀ i ∈ J x, 99/100 ≤ R x i i)
    (hθ : 0 ≤ θ) (hg : 0 ≤ g) (hb : 0 ≤ B)
    (hc : -2*log (Draw84.p d (q-1)) ≤ B*τ)
    (hprice : hellPrice q r θ g ≤ B) (hkeep : Keep x P τ θ g Z)
    (hz : residual x P τ Z ≤ e*dev x + f*hbar x P) (hbudget : B+f ≤ (d:ℝ)/2) :
    Coarse x P ((q:ℝ)*exp (-r)) ((q:ℝ)*(devPrice q r θ g+e)) := by
  refine D.to_coarse (B:=B) (D.average_gain (θ:=θ) (g:=g) (r:=r) (Z:=Z) (τ:=τ) ?_) hz hbudget
  intro a ha
  have hv := freq_law (D.law a ha) D.len
  have hs := D.positive_ref ha
  have hq' : (200:ℝ) ≤ q := by linarith only [hq]
  by_cases hh : hsrc x P a < τ
  · rw [ite_eq_left hh]
    obtain ⟨T,ht,he⟩ := hkeep a ha hh
    have h₁ := retained_scaled D.bal hq hr hd hu hdiag hv hs T ht
    have h₂ := count_large D.bal hq' a hv hs
    have h₃ := mul_le_mul_of_nonneg_right hprice (hell_nonneg (freq (P a)) (ref x a))
    have h₄ := mul_le_mul_of_nonneg_left (star_le D.bal) (show 0 ≤ exp (-r) * θ by positivity)
    unfold tilted at he
    unfold devPrice hsrc
    unfold hellPrice at h₃
    linarith only [he, mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1+θ by positivity),
      mul_le_mul_of_nonneg_left h₂ hg,h₃,h₄]
  rw [ite_eq_right hh,add_zero]
  have hd' : 0 ≤ devPrice q r θ g := by
    have hr' : 0 ≤ r := by linarith
    unfold devPrice
    positivity
  exact (D.large ha hb hc (le_of_not_gt hh)).trans (le_add_of_nonneg_left
    (add_nonneg (mul_nonneg (exp_pos _).le (star_nonneg D.bal hq' hdiag)) (mul_nonneg hd' (dev_nn x))))

theorem Profile.close_explicit (D : Profile x P) (hl : 10^36 ≤ ℓ) (hC : C ≤ ℓ)
    (hq : ℓ/2 ≤ log (q:ℝ)) (hm : ℓ ≤ 25*M)
    (hf : (d:ℝ)*q/(2*((q:ℝ)-1)^2)+M-(log q-2/√q)+e ≤ (C*ℓ^2*(q:ℝ)^(-(1/8):ℝ))/100)
    (hcomp : 2*Draw84.rate d q ≤ phi x P) (hc : Coarse x P M e)
    (hs : 0 < dev x) :
    ((J x)ᶜ.card:ℝ)+(∑ i ∈ J x, (1 - R x i i)) ≤ (q:ℝ)^(9/10:ℝ) := by
  have hp : 0 < (q:ℝ) := by linarith only [size D.bal]
  exact D.close (by linarith only [log_le_sub_one_of_pos hp,hq,hl]) (by linarith only [hq,hl])
    (by linarith only [hl]) hm hf hcomp hc hs (local_small D.bal hl hC hq)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Profile.coarse_of_keep
#print axioms PaperB.Overlap107.Profile.close_explicit

