module
public import Graph73
public import Spectrum50Replay

@[expose] public section

/-! Pointwise mixing for the uniform single-site chain in a fixed interval
    of additive slack. No graph hypotheses beyond the ensemble. -/
noncomputable section
open scoped Classical
open Finset Real PaperB
namespace PaperB.Network
set_option maxHeartbeats 2000000
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]
variable {ℓ w : ℝ} {d : ℕ}

theorem off_band_pointwise
    (hw : 0 ≤ w) (h : Error73.deg w ≤ ℓ) (he : exp ℓ = (d:ℝ))
    (hs : (d:ℝ)^6 ≤ Fintype.card V)
    (hl : ℓ - 2*log ℓ - w ≤ (d:ℝ)/Fintype.card C)
    (hu : (d:ℝ)/Fintype.card C ≤ ℓ - 2*log ℓ + log 2 - 1/10)
    (hm : Even (Fintype.card V*d)) :
    1 - 2*10^30*(d:ℝ)^10/Fintype.card V ≤
        EnsembleY50.uniform d (fun G : Network V => G.mixes C d ℓ) := by
  have hw' := Error73.window hw h he hs (Fintype.card_pos (α:=C)) hl hu
  have h₁ := mixing_tail hw h he hs hl hu hm
  have h₂ := SpectrumBX50.direct (V:=V) he hw'.min hs hm
  have hd : 16 ≤ d := by
    exact_mod_cast (show 16 ≤ (d:ℝ) by linarith only [hw'.min,he,add_one_le_exp ℓ])
  have hp : 1 < (d:ℝ) := by exact_mod_cast (show 1 < d by omega)
  have hn : d < Fintype.card V := Nat.cast_lt (α:=ℝ) |>.mp
    (lt_of_lt_of_le (lt_self_pow₀ hp (by decide : 1 < 6)) hs)
  have hb : 8*(d:ℝ)^3/Fintype.card V ≤ 10^30*(d:ℝ)^10/Fintype.card V := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    linarith only [pow_le_pow_right₀ hp.le (by decide : 3 ≤ 10),
      show 0 ≤ (d:ℝ)^10 by positivity]
  obtain ⟨m,hm⟩ := hm
  rw [←two_mul] at hm
  have hg := EnsembleY50.positive hd hn hm
  have hz : EnsembleY50.uniform d (fun G : Network V => G.mixes C d ℓ) +
      EnsembleY50.uniform d (fun G : Network V => ¬ G.mixes C d ℓ) = 1 := by
    unfold EnsembleY50.uniform
    rw [← add_div,← Nat.cast_add,Finset.card_filter_add_card_filter_not,div_self hg.ne']
  have hu' := h₁.trans (add_le_add (h₂.trans hb) (le_refl _))
  rw [show 2*10^30*(d:ℝ)^10/Fintype.card V =
    10^30*(d:ℝ)^10/Fintype.card V + 10^30*(d:ℝ)^10/Fintype.card V by ring]
  exact (sub_le_iff_le_add.mpr (hz.symm.le.trans (add_le_add (le_refl _) hu')))

#print axioms off_band_pointwise
end PaperB.Network
