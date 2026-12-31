module
public import OptimizeBR50

@[expose] public section

/-! The simultaneous lower bound for weighted centred adjacency, including all fractional vertex weights. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TiltBO50 ScalarBO50 BandsBR50 ActivateBR50
namespace LevelsBR50
set_option maxHeartbeats 1800000
variable {V : Type*} [Fintype V] {G : Network V}
    {a b p f g y u : V → ℝ} {X Y S T : Finset V}
    {n d m k q : ℕ} {ℓ r D A B L z : ℝ} {x w : V} {i j : ℤ}

open EnsembleY50 RangeF50

theorem js (H : CodeBP50.event d ℓ G) (hr : ∀ x, (G.nb x).card=d)
    (hd : 4 ≤ d) (hl : 1 ≤ ℓ) (he : ℓ ≤ d) :
    Cut62.JS G ℓ 140000 (d/(Fintype.card V:ℝ)) := by
  intro y hy hu D hD hs v
  let z := min D (d:ℝ)
  have hz : RowBQ50.budget G y z := by
    intro x hx
    apply le_min (hs x hx)
    refine (sum_le_sum fun i _ => hu i).trans_eq ?_
    rw [sum_const,nsmul_eq_mul,mul_one,hr]
  have ht := OptimizeBR50.bound H hd hl hy hu hz (le_min hD he) (min_le_right _ _) v
  rw [FormBO50.decompose] at ht
  rw [pow_two,← mul_assoc]
  refine le_trans ?_ ht
  have h₁ : 0 ≤ total y v := sum_nonneg (fun _ _ => mul_nonneg (hy _) (sq_nonneg _))
  have h₂ : √(z*ℓ) ≤ √(D*ℓ) :=
    sqrt_le_sqrt (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith))
  unfold total at h₁ ⊢
  linarith only [mul_le_mul_of_nonneg_right h₂ h₁]

theorem probability (H : Range (Fintype.card V) d q ℓ) (hm : Even (Fintype.card V*d)) :
    uniform d (fun G : Network V => ¬Cut62.JS G ℓ 140000 (exp ℓ/Fintype.card V)) ≤
      WeightedBP50.error (Fintype.card V) d ℓ := by
  obtain ⟨m,h⟩ := hm
  rw [← two_mul] at h
  rw [H.data.log]
  refine (LawM50.mono d ?_).trans (WeightedBP50.probability H h)
  intro G hr hf hu
  exact hf (js hu hr (by exact_mod_cast (show 4 ≤ (d:ℝ) by
    linarith [H.data.high,H.data.hl])) (by linarith [H.data.hl]) H.data.high)

end LevelsBR50
#print axioms LevelsBR50.probability
