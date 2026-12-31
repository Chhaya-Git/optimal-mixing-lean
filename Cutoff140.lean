module
public import Common139

@[expose] public section

/-! A gap of at most one unclassified palette already determines
connectivity by a single integer cutoff on every feasible palette. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1400000
variable {V : Type} {G : Network V} {d n q a b : ℕ} {γ : ℝ}

def feasible140 (G : Network V) (q : ℕ) : Prop := Nonempty (G.State (Fin q))

def linked140 [Fintype V] (G : Network V) (q : ℕ) : Prop :=
  ∀ s t : G.State (Fin q), Relation.ReflTransGen (G.move univ) s t

def components140 [Fintype V] (G : Network V) (q : ℕ) : Prop :=
  ∃ S : Finset (G.State (Fin q)), S.card = q.factorial ∧
    ∀ s ∈ S, ∀ t ∈ S, Relation.ReflTransGen (G.move univ) s t → t = s

theorem feasible_two140 [Nonempty V] (hr : ∀ x, (G.nb x).card = d)
    (hd : 0 < d) (h : feasible140 G q) : 2 ≤ q := by
  obtain ⟨s⟩ := h
  obtain ⟨x⟩ := ‹Nonempty V›
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (G.nb x).card by rw [hr]; exact hd)
  have he := s.property x y hy
  omega

theorem components_not_linked140 [Fintype V] (hq : 2 ≤ q) (hc : components140 G q) :
    ¬linked140 G q := by
  obtain ⟨S,hS,h⟩ := hc
  have htwo : 1 < S.card := by
    rw [hS]
    exact lt_of_lt_of_le (by decide : 1 < Nat.factorial 2) (Nat.factorial_le hq)
  obtain ⟨s,hs,t,ht,hst⟩ := one_lt_card.mp htwo
  exact fun hl => hst (h s hs t ht (hl s t)).symm

theorem isolated_components140 {G : Network (Fin n)} (h : isolated137 d q γ n G) :
    components140 G q ∧ feasible140 G q := by
  obtain ⟨S,hS,hs⟩ := h.2.2.2
  obtain ⟨s,_⟩ := card_pos.mp (show 0 < S.card by rw [hS]; exact Nat.factorial_pos q)
  exact ⟨⟨S,hS,fun t ht u _ => (hs t ht).2 u⟩,⟨s⟩⟩

theorem cutoff140 [Fintype V] [Nonempty V] (hr : ∀ x, (G.nb x).card = d) (hd : 0 < d)
    (hg : a+1 = b ∨ a+2 = b) (ha : feasible140 G a)
    (hlo : ∀ q ≤ a, feasible140 G q → components140 G q)
    (hhi : ∀ q ≥ b, mixes139 G d q) :
    ∃ c : ℕ, (c = a+1 ∨ c = b) ∧ feasible140 G c ∧
      ∀ q, feasible140 G q → (linked140 G q ↔ c ≤ q) := by
  have lower (q : ℕ) (hq : feasible140 G q) (h : linked140 G q) : a+1 ≤ q := by
    by_contra! ht
    exact components_not_linked140 (feasible_two140 hr hd hq) (hlo q (by omega) hq) h
  by_cases h : linked140 G (a+1)
  · refine ⟨a+1,Or.inl rfl,enlarge139 ha (Nat.le_succ _),fun q hq => ⟨lower q hq,?_⟩⟩
    intro hge
    by_cases he : q = a+1
    · rwa [he]
    exact (hhi q (by omega)).2.1
  refine ⟨b,Or.inr rfl,(hhi b le_rfl).1,fun q hq => ⟨?_,fun hge => (hhi q hge).2.1⟩⟩
  intro hl
  have hge := lower q hq hl
  by_contra! ht
  exact h ((show q = a+1 by omega) ▸ hl)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.feasible_two140
#print axioms PaperB.Overlap107.components_not_linked140
#print axioms PaperB.Overlap107.isolated_components140
#print axioms PaperB.Overlap107.cutoff140
