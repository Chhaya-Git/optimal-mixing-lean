module
public import TwinA50

@[expose] public section

/-! For a fixed array of target colours the opposite-slot involution pairs two prescribed pools. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 RowsO50 GraphY50 EdgesT50
namespace PoolA50
set_option maxHeartbeats 1600000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {X : Finset (Network V)} {σ : V → C} {i j : C} {d n k t m : ℕ} {ℓ β p s : ℝ} {r : Rows V C d}
open OrdersA50 TwinA50

abbrev Fiber (X : Finset (Network V)) (σ : V → C) (r : Rows V C d) :=
  {o : Ordered X d // labels σ o = r}

abbrev Table (C : Type*) := C → C → ℕ

def pool (σ : V → C) (r : Rows V C d) (i j : C) :=
  univ.filter fun a : Slot V d => σ a.1 = i ∧ r a.1 a.2 = j

def matrix (σ : V → C) (r : Rows V C d) : Table C := fun i j => (pool σ r i j).card

omit [Fintype C]

lemma mem {a : Slot V d} : a ∈ pool σ r i j ↔ σ a.1 = i ∧ r a.1 a.2 = j := by
  simp [pool]

omit [Fintype V] in
lemma label (o : Fiber X σ r) (a : Slot V d) :
    r a.1 a.2 = σ (twin o.1 a).1 := by
  exact (congrFun (congrFun o.2 a.1) a.2).symm

lemma reverses (o : Fiber X σ r) {a : Slot V d} (h : a ∈ pool σ r i j) :
    twin o.1 a ∈ pool σ r j i := by
  obtain ⟨h₁,h₂⟩ := mem.mp h
  rw [mem,← label o,label o (twin o.1 a),involution]
  exact ⟨h₂,h₁⟩

def matchPools (o : Fiber X σ r) (i j : C) : ↥(pool σ r i j) ≃ ↥(pool σ r j i) where
  toFun a := ⟨twin o.1 a.1,reverses o a.2⟩
  invFun b := ⟨twin o.1 b.1,reverses o b.2⟩
  left_inv a := Subtype.ext (involution _ a.1)
  right_inv b := Subtype.ext (involution _ b.1)

lemma symmetric (o : Fiber X σ r) (i j : C) : matrix σ r i j = matrix σ r j i := by
  simpa [matrix] using Fintype.card_congr (matchPools o i j)

omit [Fintype V] in
lemma proper (h : ∀ G ∈ X, G.proper σ) (o : Fiber X σ r) (a : Slot V d) :
    σ a.1 ≠ r a.1 a.2 := by
  rw [label o,source]
  exact h o.1.1.1 o.1.1.2 _ _ (adjacent _ _ _)

lemma diagonal (h : ∀ G ∈ X, G.proper σ) (o : Fiber X σ r) (i : C) :
    matrix σ r i i = 0 := by
  refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)
  intro a ha
  exact proper h o a ((mem.mp ha).1.trans (mem.mp ha).2.symm)

end PoolA50
#print axioms PoolA50.symmetric
#print axioms PoolA50.diagonal
