module
public import Inputs112

@[expose] public section

/-! Add a single requirement by charging its failure to the smaller event.
Only the numerical slack is divided out. Event probabilities can vanish. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {N : ℕ} {t : Cell q → ℝ} {I J A B : Finset (Fin q)} {K p : ℝ}

theorem CanDrop112.use (H : CanDrop112 d N K p) (hk : 0 ≤ K)
    {small big avoid : ℝ} (hs : 0 ≤ small)
    (he : small - big = (1-p)^d * avoid)
    (hc : (1-exp ((d:ℝ)*p - (N:ℝ)*((1-p)/2))) * avoid ≤ (K^2)^N * small) :
    small ≤ K * big := by
  obtain ⟨h₁,h₂,h₃⟩ := H
  have hx := mul_le_mul_of_nonneg_left hc (mul_nonneg hk (pow_nonneg h₁.le d))
  have hy := mul_le_mul_of_nonneg_right h₃ hs
  apply le_of_mul_le_mul_left _ h₂
  rw [show big = small - (1-p)^d * avoid by linarith only [he]]
  linarith only [hx,hy]

theorem insert_req112 (ht : Law t) (hk : 0 ≤ K) (hA : A ⊆ I) (hB : B ⊆ J)
    (h : CanDrop112 d N K p) (hm : blockMass111 t A B = 1-p)
    (hmiss : covChance111 t d (I \ A) (J \ B) - covChance111 t d I J =
      chance (d:=d) (pattern111 I J A B) t)
    (prev : Drop112 d t (I \ A) (J \ B) K) :
    covChance111 t d (I \ A) (J \ B) ≤ K * covChance111 t d I J := by
  have hz : 0 < blockMass111 t A B := hm.symm ▸ h.1
  rw [block_cond111 d hA hB hz,hm] at hmiss
  have hc := block_extra111 ht hz (I \ A) (J \ B) d N
  dsimp only at hc
  rw [hm,sub_sub_cancel] at hc
  exact h.use hk (cov_nn111 ht _ _ _) hmiss (hc.trans (prev.more ht hk N))

end PaperB.Overlap107
#print axioms PaperB.Overlap107.CanDrop112.use
#print axioms PaperB.Overlap107.insert_req112
