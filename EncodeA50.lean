module
public import PoolA50

@[expose] public section

/-! One bijection per unordered colour pair determines the ordered graph. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 RowsO50 GraphY50 EdgesT50
namespace EncodeA50
set_option maxHeartbeats 1600000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {X : Finset (Network V)} {σ : V → C} {i j : C} {d n k t m : ℕ} {ℓ β p s : ℝ} {r : Rows V C d}
open OrdersA50 TwinA50 PoolA50

abbrev Code (σ : V → C) (r : Rows V C d) :=
  ∀ e : ↥(GraphY50.all C), ↥(pool σ r e.1.1 e.1.2) ≃ ↥(pool σ r e.1.2 e.1.1)

def data (o : Fiber X σ r) : Code σ r := fun e => matchPools o e.1.1 e.1.2

variable {o u : Fiber X σ r}

lemma forward (he : data o = data u) (hi : (i,j) ∈ GraphY50.all C)
    {a : Slot V d} (ha : a ∈ pool σ r i j) :
    twin o.1 a = twin u.1 a := by
  have h : matchPools o i j = matchPools u i j := congrFun he ⟨(i,j),hi⟩
  exact congrArg (fun e : ↥(pool σ r i j) ≃ ↥(pool σ r j i) => (e ⟨a,ha⟩).1) h

lemma backward (he : data o = data u) (hi : (j,i) ∈ GraphY50.all C)
    {a : Slot V d} (ha : a ∈ pool σ r i j) :
    twin o.1 a = twin u.1 a := by
  have h : matchPools o j i = matchPools u j i := congrFun he ⟨(j,i),hi⟩
  exact congrArg (fun e : ↥(pool σ r j i) ≃ ↥(pool σ r i j) => (e.symm ⟨a,ha⟩).1) h

theorem injective (h : ∀ G ∈ X, G.proper σ) :
    Function.Injective (data (X:=X) (σ:=σ) (r:=r)) := by
  intro o u he
  apply Subtype.ext
  apply TwinA50.injective
  funext a
  have hi := GraphY50.mem.mpr (PoolA50.proper h o a)
  have ha : a ∈ pool σ r (σ a.1) (r a.1 a.2) := PoolA50.mem.mpr ⟨rfl,rfl⟩
  rcases form (σ a.1) (r a.1 a.2) with hu|hu
  · rw [hu] at hi; exact forward he hi ha
  rw [hu] at hi
  exact backward he hi ha

end EncodeA50
#print axioms EncodeA50.injective
