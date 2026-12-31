module
public import Main127

@[expose] public section

/-! Index all vertices of an ordered family of disjoint cycles by a finite
type. A permutation of that type specifies the successor in each cycle. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset

abbrev system128 (A V : Type) (d : ℕ) := A → V × (Bool → Fin d)

variable {A V : Type} {d : ℕ}

def good128 (x : system128 A V d) :=
  Function.Injective (fun i => (x i).1) ∧ ∀ i, (x i).2 false ≠ (x i).2 true

def port128 (x : system128 A V d) (i : A) (b : Bool) : V × Fin d :=
  ((x i).1,(x i).2 b)

variable {x : system128 A V d}

theorem port_pair128 (hx : good128 x) (i : A) :
    Function.Injective (x i).2 := by
  rintro (_|_) (_|_) he
  · rfl
  · exact (hx.2 i he).elim
  · exact (hx.2 i he.symm).elim
  · rfl

theorem ports_inj128 (hx : good128 x) :
    Function.Injective (fun z : A × Bool => port128 x z.1 z.2) := by
  rintro ⟨i,b⟩ ⟨k,c⟩ he
  have hik : i = k := hx.1 (congrArg (fun p : V × Fin d => p.1) he)
  subst k
  exact Prod.ext rfl (port_pair128 hx i (congrArg Prod.snd he))

def endpoints128 (hx : good128 x) (π : Equiv.Perm A) : A × Bool ↪ V × Fin d where
  toFun z := port128 x (if z.2 then z.1 else π z.1) z.2
  inj' := by
    rintro ⟨i,b⟩ ⟨k,c⟩ h
    have he : ((if b then i else π i),b) = ((if c then k else π k),c) :=
      ports_inj128 hx h
    obtain ⟨hi,rfl⟩ := Prod.mk.inj he
    cases b
    · exact Prod.ext (π.injective hi) rfl
    exact Prod.ext hi rfl

def systemChoices128 (A V : Type) (d : ℕ) :
    {x : system128 A V d // good128 x} ≃ (A ↪ V) × (A → (Bool ↪ Fin d)) where
  toFun y := (⟨fun i => (y.1 i).1,y.2.1⟩,fun i => ⟨(y.1 i).2,port_pair128 y.2 i⟩)
  invFun z := ⟨fun i => (z.1 i,z.2 i),z.1.injective,
    fun i he => Bool.false_ne_true ((z.2 i).injective he)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem count_good128 (A V : Type) [Fintype A] [Fintype V] (d : ℕ) :
    (univ.filter (fun x : system128 A V d => good128 x)).card =
      (Fintype.card V).descFactorial (Fintype.card A) * (d*(d-1))^(Fintype.card A) := by
  have h : d.descFactorial 2 = d*(d-1) := by
    rw [Nat.descFactorial_succ,Nat.descFactorial_one,mul_comm]
  rw [←Fintype.card_subtype,Fintype.card_congr (systemChoices128 A V d),
    Fintype.card_prod,Fintype.card_fun,Fintype.card_embedding_eq,
    Fintype.card_embedding_eq,Fintype.card_bool,Fintype.card_fin,h]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.port_pair128
#print axioms PaperB.Overlap107.ports_inj128
#print axioms PaperB.Overlap107.endpoints128
#print axioms PaperB.Overlap107.systemChoices128
#print axioms PaperB.Overlap107.count_good128
