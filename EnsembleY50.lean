module
public import RegularityY50

@[expose] public section

/-! The finite set of all labelled d-regular networks.
Its cardinality is the denominator of the uniform probability. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 BitsT50
namespace EnsembleY50
set_option maxHeartbeats 1400000
variable {V E : Type*} [Fintype V] {p : ℝ} {a b y v : V} {n d k m : ℕ}

open GraphY50 SliceY50 PatternY50 DegreeY50

def ensemble (V : Type*) [Fintype V] (d : ℕ) :=
  (regular V d).image graphOf

def uniform (d : ℕ) (B : Network V → Prop) :=
  (((ensemble V d).filter B).card:ℝ) / (ensemble V d).card

theorem mem {G : Network V} : G ∈ ensemble V d ↔ ∀ v, (G.nb v).card = d := by
  constructor
  · intro h
    obtain ⟨D,hD,rfl⟩ := mem_image.mp h
    exact fun v => congrFun (SliceY50.mem.mp hD).2 v
  intro h
  refine mem_image.mpr ⟨encode G,SliceY50.mem.mpr ⟨encode_sub G,?_⟩,decode G⟩
  exact funext fun v => by rw [deg,decode,h]

lemma injective (V : Type*) [Fintype V] (d : ℕ) :
    Set.InjOn (graphOf (V:=V)) ↑(regular V d) := by
  intro X hX Y hY he
  exact (recover (SliceY50.mem.mp hX).1).symm.trans
    ((congrArg encode he).trans (recover (SliceY50.mem.mp hY).1))

lemma card (V : Type*) [Fintype V] (d : ℕ) :
    (ensemble V d).card = (regular V d).card := card_image_iff.mpr (injective V d)

lemma count (d : ℕ) (B : Network V → Prop) :
    ((ensemble V d).filter B).card =
      ((regular V d).filter (fun D => B (graphOf D))).card := by
  have he : (ensemble V d).filter B =
      ((regular V d).filter (fun D => B (graphOf D))).image graphOf := by
    ext G
    simp [ensemble]
    grind
  rw [he]
  exact card_image_iff.mpr (fun _ hx _ hy he =>
    injective V d (mem_filter.mp hx).1 (mem_filter.mp hy).1 he)

theorem positive (hd : 16 ≤ d) (hn : d < Fintype.card V) (hm : Fintype.card V*d = 2*m) :
    0 < ((ensemble V d).card:ℝ) := by
  rw [card]
  have ht := RegularityY50.lower hd hn hm
  by_contra! he
  have hz := le_antisymm he (Nat.cast_nonneg _)
  rw [hz,zero_mul] at ht
  exact (exp_pos _).not_ge ht

end EnsembleY50
#print axioms EnsembleY50.mem
#print axioms EnsembleY50.count
#print axioms EnsembleY50.positive
