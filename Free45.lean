module
public import Rec45
public import OneSite44

@[expose] public section

/-! Freeing the pinned set `P = W.erase x`: cutting all edges at `P` turns the states of
`banned W x i S` together with arbitrary colours on `P` into list states of the cut network,
where the free sites forbid the `i`-colours of their neighbours in `P` (and `i x` on `S`). -/
noncomputable section
open scoped Classical
open Real Finset
open Rare44 (ind)
open PaperB Independent44 Marked44 Root44 Clipped44

namespace Free45
variable {V C : Type*} [Fintype V] [Fintype C] (G : Network V) (W : Finset V) (x : V)
  (i : G.State C) (S : Finset V)

/-- `G` with every vertex of `P` isolated. -/
def cut (G : Network V) (P : Finset V) : Network V where
  nb y := if y ∈ P then ∅ else (G.nb y).filter (· ∉ P)
  loopless y := by split_ifs <;> simp [G.loopless]
  sym y z := by
    by_cases hy : y ∈ P <;> by_cases hz : z ∈ P <;> simp [hy, hz, G.sym y z]

omit [Fintype V] in
lemma mem_cut {P : Finset V} {y z : V} :
    z ∈ (cut G P).nb y ↔ y ∉ P ∧ z ∉ P ∧ z ∈ G.nb y := by
  by_cases hy : y ∈ P <;> simp [cut, hy, and_comm]

/-- Full lists on `P = W.erase x`; elsewhere no `i`-colour of a neighbour in `P`,
and not `i x` on `S`. -/
def lists (y : V) : Finset C :=
  if y ∈ W.erase x then univ else
    univ.filter fun a => (∀ z ∈ G.nb y, z ∈ W.erase x → a ≠ i.val z) ∧ (y ∈ S → a ≠ i.val x)

variable {G W x i S}

lemma mem_lists {y : V} (hy : y ∉ W.erase x) {a : C} :
    a ∈ lists G W x i S y ↔
      (∀ z ∈ G.nb y, z ∈ W.erase x → a ≠ i.val z) ∧ (y ∈ S → a ≠ i.val x) := by
  simp [lists, hy]

variable (G W x i S)

/-- Replace the colours on `P` by `i`, keeping the replaced colours. -/
def split (hS : S ⊆ G.nb x \ W) :
    LState (cut G (W.erase x)) (lists G W x i S) ≃
      (↥(G.banned W x i S) × (↥(W.erase x) → C)) where
  toFun s := (⟨⟨fun y => if y ∈ W.erase x then i.val y else s.1.val y, by
      intro y z hz
      by_cases hy : y ∈ W.erase x <;> by_cases hz' : z ∈ W.erase x <;>
        simp only [hy, hz', ↓reduceIte]
      · exact i.2 y z hz
      · exact fun e => ((mem_lists hz').mp (s.2 z)).1 y ((G.sym _ _).mp hz) hy e.symm
      · exact ((mem_lists hy).mp (s.2 y)).1 z hz hz'
      · exact s.1.2 y z ((mem_cut G).mpr ⟨hy, hz', hz⟩)⟩,
    mem_filter.mpr ⟨mem_univ _, fun y hy => by simp [hy], fun y hyS => by
      have hy : y ∉ W.erase x := fun h => (mem_sdiff.mp (hS hyS)).2 (mem_of_mem_erase h)
      simp only [hy, ↓reduceIte]
      exact ((mem_lists hy).mp (s.2 y)).2 hyS⟩⟩,
    fun p => s.1.val p)
  invFun q := ⟨⟨fun y => if h : y ∈ W.erase x then q.2 ⟨y, h⟩ else q.1.1.val y, by
      intro y z hz
      obtain ⟨hy, hz', hyz⟩ := (mem_cut G).mp hz
      simp only [hy, hz', ↓reduceDIte]
      exact q.1.1.2 y z hyz⟩, by
      intro y
      have hb := (mem_filter.mp q.1.2).2
      by_cases hy : y ∈ W.erase x
      · simp [lists, hy]
      · simp only [hy, ↓reduceDIte]
        exact (mem_lists hy).mpr
          ⟨fun z hz hzP e => q.1.1.2 y z hz (e.trans (hb.1 z hzP).symm), hb.2 y⟩⟩
  left_inv s := by
    apply Subtype.ext; apply Subtype.ext; funext y
    by_cases hy : y ∈ W.erase x <;> simp [hy]
  right_inv q := by
    have hb := (mem_filter.mp q.1.2).2
    refine Prod.ext (Subtype.ext (Subtype.ext (funext fun y => ?_))) (funext fun p => ?_)
    · by_cases hy : y ∈ W.erase x <;> simp [hy, hb.1 y]
    · simp [p.2]

theorem sub (hS : S ⊆ G.nb x \ W) (y : V) (hy : y ∉ W)
    (s : LState (cut G (W.erase x)) (lists G W x i S)) :
    act (lists G W x i S) s y ⊆ G.legal y ((split G W x i S hS s).1.val) := by
  have hyP : y ∉ W.erase x := fun h => hy (mem_of_mem_erase h)
  intro a ha
  obtain ⟨hl, hn⟩ := mem_filter.mp ha
  refine (G.allowed _ _ _).mpr fun z hz => ?_
  change a ≠ if z ∈ W.erase x then i.val z else s.1.val z
  by_cases hzP : z ∈ W.erase x
  · simp only [hzP, ↓reduceIte]; exact ((mem_lists hyP).mp hl).1 z hz hzP
  · simp only [hzP, ↓reduceIte]; exact hn z ((mem_cut G).mpr ⟨hyP, hzP, hz⟩)

end Free45
#print axioms Free45.split
#print axioms Free45.sub
