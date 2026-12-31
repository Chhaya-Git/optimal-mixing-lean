module
public import Applied50
public import Penalty51
public import Negative51

@[expose] public section

/-! Fibrewise version of the new high-energy bound. -/
noncomputable section
open scoped Classical
open Real Finset PaperB Independent44 Pins50 Moment50 Transport50
open Flags.Secant.Adaptive PaperB.Fibres
namespace Cutoff51
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
    {K ℓ κ : ℝ} {h : ℕ} {U : Finset V}
set_option maxHeartbeats 1200000

theorem lower
    (F : Frame45.Frame G (fun _ => (univ : Finset C)) ℓ K)
    (hU : sparseClosed G.nb h Uᶜ) (hh : (h:ℝ) ≤ ℓ^2) (hκ : 10000 ≤ κ)
    (conf : ∀ (i : G.State C) (g : Space G U i → ℝ),
      -(10 * √(exp ℓ)) * ((1/(κ*ℓ)) * Rates49.energy (κ*ℓ) g) ≤ conflict (κ*ℓ) g) :
    Fibre.lower G.uniform (G.siteLaw C (κ*ℓ)) U (G.pin U)
      (weights G U (Fintype.card C) ℓ) (20 * √(exp ℓ)/(κ*ℓ)) := by
  intro a hp f
  obtain ⟨i,hi⟩ : ∃ i : G.State C, G.pin U i = a := by
    by_contra! h
    simp [fibreMass,h] at hp
  subst a
  let w := weights G U (Fintype.card C) ℓ
  have H := Pins50.frame G U i F hU hh
  have hw : Square50.Weights (free G U) w := Bound50.actual H (Pins50.sub G U)
  let g := pull U i f
  have hb := Bound50.smaller H hκ hw g (show (0:ℝ) ≤ 1/64 by norm_num)
  have he : conflict (κ*ℓ) g ≤ Forms50.weighted (κ*ℓ) g w := by
    unfold squareBound at hb
    linarith only [hb, diag_nn (κ*ℓ) g]
  have hd := (conf i g).trans he
  unfold g at hd
  rw [energy_eq, weighted_eq] at hd
  have hn : (0:ℝ) < Fintype.card (Space G U i) := by
    have e : Nonempty (Space G U i) :=
      ⟨Pins50.lift G U i ⟨i,rfl⟩ (fun v => i.val v)⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  apply le_of_mul_le_mul_left _ hn
  refine le_trans (le_of_eq ?_) hd
  ring
end Cutoff51
#print axioms Cutoff51.lower
