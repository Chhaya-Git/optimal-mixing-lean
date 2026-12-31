module
public import Price91

@[expose] public section

namespace PaperB.Penalty87
open Real

/-- Absorb the marking, incidence and deletion costs in the two
penalties on exterior and flexible sites. Only the exceptional sites
are charged separately. -/
theorem absorb91 {n k b g z W B D θ d ℓ : ℝ}
    (hn : 0 < n) (hl : 0 ≤ ℓ) (hd : 0 < d) (hb : 0 ≤ b) (hg : 0 ≤ g)
    (hz : 0 ≤ z) (hw : 0 ≤ W) (hB : 0 ≤ B) (hw' : W ≤ 2*B*g)
    (hv : n-k = b+g+z+W) (hk : 4/5*n ≤ k) (hD : 100*ℓ ≤ D)
    (hθ : 15*(1+2*B)*ℓ ≤ θ) (he : 5*D / sqrt d ≤ ℓ) :
    3*ℓ*(n-k) + W*ℓ + (n-k)*ℓ +
      (-(17/100)*D*k*(b/n) - θ*k*(g/n) + 5*D*(b+g+2*(n-k))/sqrt d) +
      3*ℓ*b + 3*ℓ*g ≤ 11*ℓ*z := by
  have he₁ : 5*D*(b+g+2*(n-k))/sqrt d ≤ ℓ*(b+g+2*(n-k)) := by
    have hd₀ := sqrt_pos_of_pos hd
    rw [div_le_iff₀ hd₀] at he ⊢
    have haux : 0 ≤ b+g+2*(n-k) := by rw [hv]; positivity
    linarith only [mul_le_mul_of_nonneg_right he haux]
  have hb₁ : 80*ℓ*b ≤ D*k*(b/n) := by
    rw [← mul_div_assoc, le_div_iff₀ hn]
    have h₁ := mul_le_mul hD hk (by positivity) (by linarith only [hl,hD])
    linarith only [mul_le_mul_of_nonneg_right h₁ hb]
  have hg₁ : 12*ℓ*(g+W) ≤ θ*k*(g/n) := by
    have h₁ : 12*ℓ*(g+W) ≤ 12*ℓ*(g+2*B*g) :=
      mul_le_mul_of_nonneg_left (by linarith only [hw']) (by positivity)
    apply h₁.trans
    rw [← mul_div_assoc, le_div_iff₀ hn]
    have h₂ := mul_le_mul hθ hk (by positivity) (le_trans (by positivity) hθ)
    linarith only [mul_le_mul_of_nonneg_right h₂ hg]
  have hcost := mul_nonneg hl (show 0 ≤ 18/5*b+2*g+5*W+5*z by positivity)
  linarith only [he₁, hb₁, hg₁, hcost, congrArg (fun x => ℓ*x) hv]

end PaperB.Penalty87
#print axioms PaperB.Penalty87.absorb91
