module
public import Main126
public import Mathlib.Data.Fintype.CardEmbedding

@[expose] public section

/-! A slot embedding that preserves mates chooses a distinct target pair
for each source pair, together with one orientation per pair. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset

variable {k m : ℕ}

theorem pair_inj128 (f : (Fin k × Bool) ↪ (Fin m × Bool))
    (h : ∀ i, ((f (i,true)).1, !(f (i,true)).2) = f (i,false)) :
    Function.Injective (fun i => (f (i,true)).1) := by
  intro i j hij
  by_cases he : (f (i,true)).2 = (f (j,true)).2
  · exact congrArg Prod.fst (f.injective (Prod.ext hij he))
  have hn : (!(f (i,true)).2) = (f (j,true)).2 := by
    cases hi : (f (i,true)).2 <;> cases hj : (f (j,true)).2 <;> simp_all
  have hf : f (i,false) = f (j,true) := (h i).symm.trans (Prod.ext hij hn)
  exact congrArg Prod.fst (f.injective hf)

def slotEquiv128 (k m : ℕ) :
    {f : (Fin k × Bool) ↪ (Fin m × Bool) //
      ∀ i, ((f (i,true)).1, !(f (i,true)).2) = f (i,false)} ≃
      (Fin k ↪ Fin m) × (Fin k → Bool) where
  toFun f := (⟨fun i => (f.val (i,true)).1,pair_inj128 f.val f.property⟩,
    fun i => (f.val (i,true)).2)
  invFun g := ⟨⟨fun p => (g.1 p.1,if p.2 then g.2 p.1 else !(g.2 p.1)),by
    rintro ⟨i,b⟩ ⟨j,c⟩ he
    have hij : i = j := g.1.injective (congrArg Prod.fst he)
    subst j
    have hh : (if b then g.2 i else !(g.2 i)) = (if c then g.2 i else !(g.2 i)) :=
      congrArg Prod.snd he
    cases b <;> cases c <;> cases ha : g.2 i <;> simp_all⟩,fun _ => rfl⟩
  left_inv f := by
    apply Subtype.ext
    apply Function.Embedding.ext
    rintro ⟨i,b⟩
    cases b
    · exact f.property i
    rfl
  right_inv _ := rfl

theorem slots128 (k m : ℕ) :
    (univ.filter fun f : (Fin k × Bool) ↪ (Fin m × Bool) =>
      ∀ i, ((f (i,true)).1, !(f (i,true)).2) = f (i,false)).card =
      m.descFactorial k * 2 ^ k := by
  rw [←Fintype.card_subtype,Fintype.card_congr (slotEquiv128 k m),
    Fintype.card_prod,Fintype.card_fun,Fintype.card_embedding_eq,
    Fintype.card_bool,Fintype.card_fin,Fintype.card_fin]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.pair_inj128
#print axioms PaperB.Overlap107.slotEquiv128
#print axioms PaperB.Overlap107.slots128
