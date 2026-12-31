module
public import TallBU50

@[expose] public section

/-! The additive part of the disjoint cut bound is summable across levels. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TiltBO50 ScalarBO50 BandsBR50 ActivateBR50 ScopeH50
namespace CostBU50
set_option maxHeartbeats 1800000
variable {V : Type*} [Fintype V] {G : Network V}
    {a b p f g y u : V → ℝ} {X Y S T : Finset V}
    {n d m k q : ℕ} {ℓ r D A B L z : ℝ} {x w : V} {σ : ℝ} {i j : ℤ}

open HeightBU50 TallBU50

def cost (ℓ n d s : ℝ) := 2*ℓ*s + n*ℓ*(d*s/n)^2

lemma estimate {h s n d : ℝ} (hn : 0 < n) (hs : 0 ≤ s) (hd : 0 < d)
    (hl : 10^36 ≤ ℓ) (hk : ℓ^24 ≤ h) (hu : d ≤ h^2*ℓ^4)
    (hm : ℓ^12*(h^2*s) ≤ 4096*n) :
    cost ℓ n d s ≤ h^2*s/100000 ∧ cost ℓ n d s ≤ n := by
  have hp : 1 ≤ ℓ := by linarith
  have hl' : 0 < ℓ := by linarith
  have hb : ℓ^2 ≤ h := (pow_le_pow_right₀ hp (by decide : 2 ≤ 24)).trans hk
  have hh : 0 < h := by linarith [show 0 < ℓ^2 by positivity]
  have hh' : 1000000*ℓ ≤ h^2 := by
    linarith only [mul_le_mul_of_nonneg_right hl hl'.le,hb,hl',
      le_self_pow₀ (show 1 ≤ h from (one_le_pow₀ hp).trans hb) (by decide : 2≠0)]
  have he : ℓ^8*(d*s) ≤ 4096*n := by
    linarith only [hm,mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ ℓ^8*s)]
  have hg : 1000000*ℓ^5*(d*s) ≤ n := by
    have h₁ : 4096000000*ℓ^5 ≤ ℓ^8 := by
      linarith only [mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ ℓ^5),
        pow_le_pow_right₀ hp (by decide : 6 ≤ 8),show 0 ≤ ℓ^5 by positivity]
    linarith only [he,mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ d*s)]
  have h₂ : n*ℓ*(d*s/n)^2 ≤ h^2*s/1000000 := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 1000000*ℓ*d*s^2),
      mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ h^2*s)]
  have h₃ : cost ℓ n d s ≤ h^2*s/100000 := by
    unfold cost
    linarith only [mul_le_mul_of_nonneg_right hh' hs,h₂,show 0 ≤ h^2*s by positivity]
  exact ⟨h₃,h₃.trans (by linarith only [hn,hm,le_mul_of_one_le_left (by positivity : 0 ≤ h^2*s) (one_le_pow₀ (n:=12) hp)])⟩

lemma fit (H : Data (Fintype.card V) d ℓ) (h : Height d k ℓ) (W : Tall u ℓ)
    (hi : ℓ^6 ≤ 2*scale i) :
    cost ℓ (Fintype.card V) d (pool u k i).card ≤
        (k:ℝ)^2*(pool u k i).card/100000 ∧
      cost ℓ (Fintype.card V) d (pool u k i).card ≤ Fintype.card V := by
  refine estimate H.hn (Nat.cast_nonneg _) H.hd H.min h.min ?_ ?_
  · have he := pow_le_pow_left₀ (sqrt_nonneg _) h.low 2
    rw [Real.sq_sqrt H.hd.le,mul_pow,← pow_mul] at he
    exact he
  have he := pow_le_pow_left₀ (by positivity) hi 2
  rw [← pow_mul,show 6*2=12 by decide] at he
  linarith only [mul_le_mul_of_nonneg_right he
    (by positivity : 0 ≤ (k:ℝ)^2 * (pool u k i).card),(pool_sum u k i).trans W.norm]

end CostBU50
#print axioms CostBU50.fit
