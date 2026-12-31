module
public import Tour127
public import Mathlib.Data.Fintype.CardEmbedding

@[expose] public section

/-! A good tour chooses distinct vertices and two different labelled ports
at each chosen vertex. All of these ports are distinct. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset

variable {V : Type} {d j : ℕ} {x : tour127 V d j}

private theorem port_pair127 (h : good127 x) (i : Fin (j+1)) :
    Function.Injective (x i).2 := by
  rintro (_|_) (_|_) he
  · rfl
  · exact (h.2 i he).elim
  · exact (h.2 i he.symm).elim
  · rfl

theorem ports_inj127 (h : good127 x) :
    Function.Injective (fun z : Fin (j+1) × Bool => port127 x z.1 z.2) := by
  rintro ⟨i,u⟩ ⟨k,v⟩ he
  have hik : i = k := h.1 (congrArg (fun p : V × Fin d => p.1) he)
  subst k
  exact Prod.ext rfl (port_pair127 h i (congrArg Prod.snd he))

theorem support_card127 (h : good127 x) : (support127 x).card = 2*(j+1) := by
  rw [support127,card_image_of_injective _ (ports_inj127 h),card_univ,
    Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,mul_comm]

private def choices127 (V : Type) (d j : ℕ) :
    {x : tour127 V d j // good127 x} ≃
      (Fin (j+1) ↪ V) × (Fin (j+1) → (Bool ↪ Fin d)) where
  toFun y := (⟨fun i => (y.1 i).1,y.2.1⟩,fun i => ⟨(y.1 i).2,port_pair127 y.2 i⟩)
  invFun z := ⟨fun i => (z.1 i,z.2 i),z.1.injective,
    fun i he => Bool.false_ne_true ((z.2 i).injective he)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem count_good127 (V : Type) [Fintype V] (d j : ℕ) :
    (univ.filter (fun x : tour127 V d j => good127 x)).card =
      (Fintype.card V).descFactorial (j+1) * (d*(d-1))^(j+1) := by
  have h : d.descFactorial 2 = d*(d-1) := by
    rw [Nat.descFactorial_succ,Nat.descFactorial_one,mul_comm]
  rw [←Fintype.card_subtype,Fintype.card_congr (choices127 V d j),
    Fintype.card_prod,Fintype.card_fun,Fintype.card_embedding_eq,
    Fintype.card_embedding_eq,Fintype.card_bool,Fintype.card_fin,Fintype.card_fin,h]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.ports_inj127
#print axioms PaperB.Overlap107.support_card127
#print axioms PaperB.Overlap107.count_good127
