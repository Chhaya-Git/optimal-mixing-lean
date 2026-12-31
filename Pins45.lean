module
public import Free45
public import Centre45

@[expose] public section

/-! Transfer from the list-colouring graph to a conditional uniform colouring,
including the additional prohibition at the previously processed neighbours. -/
noncomputable section
open Real Finset
open scoped Classical
open Rare44 (ind ind_pos ind_neg ind_nonneg)
open PaperB Independent44 Root44 Marked44 Compose44 Clipped44 Bounded44 Window44 Predict44
open Steps44 (v z)
open Loss44 (tol)
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
open Frame45 Centre45 Free45
namespace Pins45

lemma pullback {Ω Ξ Γ : Type*} [Fintype Ω] [Fintype Ξ] [Fintype Γ]
    [Nonempty Γ] (E : Ω ≃ Ξ × Γ) (p : Ξ → Prop) (r : Ω → Prop)
    (h : ∀ s, p (E s).1 → r s) (hq : 4 * Rare44.mass r ≤ Fintype.card Ω) :
    4 * Rare44.mass p ≤ Fintype.card Ξ := by
  have hp : Rare44.mass (fun s => p (E s).1) = Rare44.mass p * Fintype.card Γ := by
    rw [Rare44.mass, Rare44.mass, E.sum_comp (fun u => ind (p u.1)), Fintype.sum_prod_type]
    simp [mul_sum, mul_comm]
  have hm := Rare44.mass_mono h
  rw [hp] at hm
  rw [Fintype.card_congr E, Fintype.card_prod, Nat.cast_mul] at hq
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < Fintype.card Γ by exact_mod_cast Fintype.card_pos)
  rw [mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_left hm (by norm_num)) hq

variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
  {ℓ K : ℝ}

theorem count (W : Finset V) (x : V) (i : G.State C) (S : Finset V) (hS : S ⊆ G.nb x \ W)
    (y : V) (hy : y ∉ W)
    (H : Frame (cut G (W.erase x)) (lists G W x i S) ℓ K) (M : Rows H y) :
    4 * (G.shortList y (G.banned W x i S)).card ≤ (G.banned W x i S).card := by
  let _ : Nonempty C := Fintype.card_pos_iff.mp H.hq
  have h := pullback (Free45.split G W x i S hS) (fun t => (G.legal y t.1).card < 4)
    _ (fun s hs => by
      have hsub := (card_le_card (Free45.sub G W x i S hS y hy s)).trans hs.le
      have hr : ((act (lists G W x i S) s y).card : ℝ) ≤ 4 := by exact_mod_cast hsub
      unfold Frame45.short
      linarith [H.min]) (Centre45.quarter H y M)
  rw [Fintype.card_coe] at h
  have h' : (4:ℝ) * (G.shortList y (G.banned W x i S)).card ≤ (G.banned W x i S).card := by
    rw [Network.shortList, Network.card_filter_mass]
    exact h
  exact_mod_cast h'

end Pins45
#print axioms Pins45.count
