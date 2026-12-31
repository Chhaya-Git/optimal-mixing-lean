module
public import PlanE50

@[expose] public section

/-! A cut-graph list state realises a plan when pin colours have
been restored and its lists express exactly the prescribed constraints. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Rare44
open Root44 Marked44
namespace RealizeE50
set_option maxHeartbeats 1900000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
  {L : V → Finset C} {x v y : V} {a i : C} {m k k₀ N : ℕ} {ℓ b p : ℝ}

open PlanE50

abbrev cut (d : Plan G C) := Free45.cut G d.pins
abbrev space (d : Plan G C) (L : V → Finset C) := LState (cut d) L

structure Matches (d : Plan G C) {L : V → Finset C} (s : space d L) : Prop where
  full : ∀ v ∈ d.pins, L v = univ
  same : ∀ v, v ∉ d.pins → d.state.val v = s.1.val v
  lists : ∀ v, v ∉ d.pins → ∀ i, i ∈ L v ↔
    (∀ y ∈ G.nb v, y ∈ d.pins → i ≠ d.state.val y) ∧ (v ∈ d.extra → i ≠ d.ban)

variable {d : Plan G C} {s : space d L} (h : Matches d s)
include h

lemma names (hv : v ∉ d.pins) : act L s v = d.names v := by
  ext i
  rw [act,mem_filter,h.lists v hv,d.names_iff]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,ha⟩
    refine ⟨fun y hy => ?_,h₂⟩
    by_cases e : y ∈ d.pins
    · exact h₁ y hy e
    rw [h.same y e]
    exact ha y ((Free45.mem_cut G).mpr ⟨hv,e,hy⟩)
  rintro ⟨h₁,h₂⟩
  refine ⟨⟨fun y hy _ => h₁ y hy,h₂⟩,fun y hy => ?_⟩
  have he := (Free45.mem_cut G).mp hy
  rw [← h.same y he.2.1]
  exact h₁ y he.2.2

lemma actual (hv : v ∈ d.pins) : act L s v = univ := by
  rw [act,h.full v hv]
  exact filter_true_of_mem fun _ _ y hy => (((Free45.mem_cut G).mp hy).1 hv).elim

lemma brief (hm : m ≤ Fintype.card C) (v : V) : GridD50.short m s v ↔ d.brief m v := by
  unfold GridD50.short Independent44.skip Plan.brief
  by_cases hv : v ∈ d.pins
  · rw [actual h hv,card_univ]
    simp [hv,not_lt.mpr hm]
  rw [names h hv]
  simp [hv]

lemma step {z : V} (hz : z ∈ Shape45.S (cut d) v v d.mark) (m : ℕ) (i : C) :
    d.factor m i z =
      1 - (Draw44.unif (eff L m s z) (Draw44.eff_nonempty L m s z)).p i := by
  have he := (Free45.mem_cut G).mp (Shape45.S_sub _ _ _ _ hz)
  have hu := he.2.1
  have hn : z ≠ d.mark := by
    unfold Shape45.S at hz
    simp only [mem_filter] at hz
    exact hz.2.2.1
  rw [Plan.factor,Plan.frozen,Draw44.unif_p,← names h hu,h.same z hu]
  simp only [hu,hn,false_or,eff,Independent44.skip]
  by_cases hk : (act L s z).card < m
  · by_cases hh : i = s.1.val z <;> simp [hk,hh,ind]
  simp [hk]

end RealizeE50
#print axioms RealizeE50.names
#print axioms RealizeE50.brief
#print axioms RealizeE50.step
