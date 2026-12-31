module
public import Occupancy50Replay

@[expose] public section

/-! Order the neighbours of every vertex and record the colour seen at each position. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 RowsO50 GraphY50 EdgesT50
namespace OrdersA50
set_option maxHeartbeats 1600000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {X : Finset (Network V)} {σ : V → C} {i j : C} {d n k t m : ℕ} {ℓ β p r s : ℝ}

abbrev order (G : Network V) (d : ℕ) := ∀ v : V, Fin d ≃ ↥(G.nb v)
abbrev Ordered (X : Finset (Network V)) (d : ℕ) := Σ G : ↥X, order G.1 d

def target (o : Ordered X d) : Rows V V d := fun v i => (o.2 v i).1

def labels (σ : V → C) (o : Ordered X d) : Rows V C d :=
  fun v i => σ (target o v i)

lemma count (hd : ∀ G ∈ X, ∀ v, (G.nb v).card = d) :
    Fintype.card (Ordered X d) = X.card*d.factorial^Fintype.card V := by
  have he (G : ↥X) (v : V) : Fintype.card (Fin d ≃ ↥(G.1.nb v)) = d.factorial := by
    have hu : Fintype.card (Fin d) = Fintype.card ↥(G.1.nb v) := by
      rw [Fintype.card_fin,Fintype.card_coe,hd G.1 G.2]
    rw [Fintype.card_equiv (Fintype.equivOfCardEq hu),Fintype.card_fin]
  rw [Fintype.card_sigma]
  simp only [order,Fintype.card_pi,he,prod_const,card_univ,sum_const,smul_eq_mul,Fintype.card_coe]

omit [Fintype V] in
lemma adjacent (o : Ordered X d) (v : V) (i : Fin d) : target o v i ∈ o.1.1.nb v :=
  (o.2 v i).2

omit [Fintype V] in
lemma range (o : Ordered X d) (v y : V) :
    y ∈ o.1.1.nb v ↔ ∃ i, target o v i = y := by
  constructor
  · intro h
    exact ⟨(o.2 v).symm ⟨y,h⟩,by simp [target]⟩
  rintro ⟨i,rfl⟩
  exact adjacent _ _ _

omit [Fintype V] in
lemma injective : Function.Injective (target (X:=X) (d:=d)) := by
  rintro ⟨G,o⟩ ⟨H,u⟩ he
  have h : G = H := by
    apply Subtype.ext
    refine GraphY50.ext fun v => ?_
    apply Finset.ext
    intro y
    rw [range (X:=X) ⟨G,o⟩ v y,range (X:=X) ⟨H,u⟩ v y,he]
  subst H
  suffices o = u by rw [this]
  exact funext fun v => Equiv.ext fun i => Subtype.ext (congrFun (congrFun he v) i)

end OrdersA50
#print axioms OrdersA50.count
#print axioms OrdersA50.injective
