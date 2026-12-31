module
public import Main142

@[expose] public section

/-! A uniform event for both sides of the gap and the least pointwise accuracy time. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Flags Flags.Secant Results110 Redraw93
variable {V : Type} [Fintype V] {d : ℕ} {G : Network V}

def estimates142 (d : ℕ) (G : Network V) : Prop :=
  mainSide d G ∧ ∀ q, Q d q →
    (∀ f : G.State (Fin q) → ℝ, tot G.uniform f = 0 →
      (1/(2*10^10))/Fintype.card V * mass G.uniform f ≤
        mass G.uniform f - pair G.uniform (G.heat f) f) ∧
    (∃ f : G.State (Fin q) → ℝ, tot G.uniform f = 0 ∧ 0 < mass G.uniform f ∧
      mass G.uniform f - pair G.uniform (G.heat f) f ≤
        (1/(Fintype.card V:ℝ))*mass G.uniform f) ∧
    ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∃ t : ℕ, IsLeast {k | accuracy G q η k} t ∧
        ((Fintype.card V:ℝ)-1)*log (1/η) ≤ t ∧
        t ≤ ⌈10^14*(d:ℝ)^3*(log d)^11*Fintype.card V*log (Fintype.card V) +
          2*10^10*Fintype.card V*log (1/η)⌉₊

theorem estimates_of142 (hd : 16 ≤ d) (hn : 1 < Fintype.card V)
    (hg : rapid106 d G) : estimates142 d G := by
  have hp : 0 < Fintype.card V := by omega
  have hs := of_rapid hd hp hg
  refine ⟨hs,?_⟩
  intro q hq
  have htwo : 2 ≤ q := hq.1
  let _ : Nonempty (Fin q) := ⟨⟨0,by omega⟩⟩
  have he := (hs q hq).1
  obtain ⟨f,hf,hp',hw⟩ := witness142 (G:=G) hp htwo he
  obtain ⟨_,hl,hu⟩ := hg.2 q (test_iff.mp hq)
  refine ⟨hl,⟨f,hf,hp',by linarith only [hw]⟩,?_⟩
  intro η hη hη'
  have hub := hu η hη hη' _ (Nat.le_ceil _)
  have hex : ∃ t, accuracy G q η t := ⟨_,hub⟩
  exact ⟨Nat.find hex,⟨Nat.find_spec hex,fun _ hk => Nat.find_min' hex hk⟩,
    time_lower142 hn htwo he hη (Nat.find_spec hex),Nat.find_min' hex hub⟩

theorem uniform142 : ∃ d₀ : ℕ, 16 ≤ d₀ ∧
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (V : Type) [Fintype V],
    N ≤ Fintype.card V → ∀ d : ℕ, d₀ ≤ d → Even (Fintype.card V*d) →
    (d:ℝ)^6*log d ≤ Fintype.card V →
    1-ε ≤ EnsembleY50.uniform d (fun G : Network V => estimates142 d G) := by
  obtain ⟨d₀,h₀,hr⟩ := palette_uniform106.{0}
  refine ⟨d₀,h₀,?_⟩
  intro ε he
  obtain ⟨N,hN⟩ := hr ε he
  refine ⟨max 2 N,?_⟩
  intro V _ hn d hd hm hs
  obtain ⟨hv,hv'⟩ := max_le_iff.mp hn
  refine (hN V hv' d hd hm hs).trans ?_
  unfold EnsembleY50.uniform
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (Nat.cast_nonneg _)
  intro G hG
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hG
  exact mem_filter.mpr ⟨h₁,estimates_of142 (h₀.trans hd) hv h₂⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.estimates_of142
#print axioms PaperB.Overlap107.uniform142
