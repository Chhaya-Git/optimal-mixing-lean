module
public import Walk129

@[expose] public section

/-! An ordered tuple of labelled tours is an array indexed by a disjoint union of cyclic position sets. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open scoped Fin.CommRing
variable {B V : Type} {j : B → ℕ} {n d : ℕ}

abbrev pos129 {B : Type} (j : B → ℕ) := Σ b : B, Fin (j b+1)

def turn129 (j : B → ℕ) : Equiv.Perm (pos129 j) where
  toFun z := ⟨z.1,z.2+1⟩
  invFun z := ⟨z.1,z.2-1⟩
  left_inv := by rintro ⟨b,i⟩; simp
  right_inv := by rintro ⟨b,i⟩; simp

def rows129 (j : B → ℕ) (V : Type) (d : ℕ) :
    system128 (pos129 j) V d ≃ (∀ b, tour127 V d (j b)) where
  toFun x b i := x ⟨b,i⟩
  invFun y z := y z.1 z.2
  left_inv _ := rfl
  right_inv _ := rfl

variable {p p' : V × Fin d → V × Fin d} {x : system128 (pos129 j) V d}

def fit129 (j : B → ℕ) (p : V × Fin d → V × Fin d) (x : system128 (pos129 j) V d) :=
  (∀ b, runs127 p (rows129 j V d x b)) ∧
    Function.Injective (fun b => support127 (rows129 j V d x b))

def distinct129 {A : Type} (x : system128 A V d) :=
  Function.Injective (fun i => (x i).1)

theorem realizes_iff129 :
    realizes128 (turn129 j) p x ↔ fit129 j p x ∧ distinct129 x := by
  constructor
  · rintro ⟨⟨hi,hb⟩,he⟩
    refine ⟨⟨fun b => ⟨⟨?_,fun i => hb ⟨b,i⟩⟩,fun i => he ⟨b,i⟩⟩,?_⟩,hi⟩
    · intro i l hil
      have heq : (⟨b,i⟩ : pos129 j) = ⟨b,l⟩ := hi hil
      exact eq_of_heq (Sigma.mk.inj heq).2
    intro b c hs
    have hm := port_mem127 (rows129 j V d x b) 0 true
    rw [show support127 (rows129 j V d x b) = support127 (rows129 j V d x c) from hs] at hm
    obtain ⟨⟨i,u⟩,_,heq⟩ := mem_image.mp hm
    have eq : (⟨c,i⟩ : pos129 j) = ⟨b,0⟩ := hi (congrArg (fun z : V × Fin d => z.1) heq)
    exact (congrArg Sigma.fst eq).symm
  rintro ⟨⟨hr,_⟩,hi⟩
  exact ⟨⟨hi,fun i => (hr i.1).1.2 i.2⟩,fun i => (hr i.1).2 i.2⟩

theorem same_mate129 (hp : Function.Involutive p) (hp' : Function.Involutive p')
    {k : ℕ} {y : tour127 V d k} (hy : runs127 p y) (hy' : runs127 p' y)
    {z : V × Fin d} (hz : z ∈ support127 y) : p z = p' z := by
  obtain ⟨⟨i,b⟩,_,rfl⟩ := mem_image.mp hz
  change p (port127 y i b) = p' (port127 y i b)
  cases b
  · have h := hy.2 (i-1)
    have h' := hy'.2 (i-1)
    rw [sub_add_cancel] at h h'
    exact (congrArg p h.symm).trans ((hp _).trans ((hp' _).symm.trans (congrArg p' h')))
  exact (hy.2 i).trans (hy'.2 i).symm

end PaperB.Overlap107
#print axioms PaperB.Overlap107.realizes_iff129
#print axioms PaperB.Overlap107.same_mate129
