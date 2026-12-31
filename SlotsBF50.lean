module
public import SampleBE50

@[expose] public section

/-! A deal puts labelled vertex stubs bijectively into the slots of oriented edges. -/
noncomputable section
open scoped Classical
open Finset Real HistBE50 ProjectBE50 ModeBE50
namespace SlotsBF50
set_option maxHeartbeats 1900000
variable {V X Y I J : Type*} [Fintype V] [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {g : V → I} {f : I → ℕ} {n d m s t k : ℕ}

abbrev Slots (m : ℕ) := Fin m × Bool
abbrev Deals (V : Type*) (d m : ℕ) := Slots m ≃ V × Fin d
def source (e : Deals V d m) (x : Slots m) := (e x).1
def allowed (R : I → I → Prop) (w : Slots m → I) := ∀ j : Fin m, R (w (j,false)) (w (j,true))
def succeeds (R : I → I → Prop) (g : V → I) (e : Deals V d m) :=
  allowed R (g ∘ source e)

def prob (P : Deals V d m → Prop) :=
  ((univ.filter P).card:ℝ)/Fintype.card (Deals V d m)

def budget (I : Type*) [Fintype I] (m : ℕ) := price I (2*m)

lemma slots (m : ℕ) : Fintype.card (Slots m) = 2*m := by
  simp [Slots,mul_comm]

lemma size (h : Fintype.card V*d = 2*m) :
    Fintype.card (Slots m) = Fintype.card (V × Fin d) := by
  rw [slots,Fintype.card_prod,Fintype.card_fin,h]

lemma count (h : Fintype.card V*d = 2*m) :
    Fintype.card (Deals V d m) = (2*m).factorial := by
  exact (Fintype.card_equiv (Fintype.equivOfCardEq (size h))).trans
    (congrArg Nat.factorial (slots m))

lemma nonempty (h : Fintype.card V*d = 2*m) :
    0 < (Fintype.card (Deals V d m):ℝ) := by
  rw [count h]
  exact Nat.cast_pos.mpr (Nat.factorial_pos _)

omit [Fintype I] in
lemma law (e : Deals V d m) (g : V → I) :
    freq (g ∘ source e) = fun i => freq g i*d := by
  exact (perm e (g ∘ Prod.fst)).trans (stubs _ _)

omit [Fintype I] in
lemma by_pairs (g : Slots m → I) (i : I) :
    freq g i = ∑ j : Fin m,
      ((if g (j,false) = i then 1 else 0) + if g (j,true) = i then 1 else 0) := by
  rw [HistBE50.sum,Fintype.sum_prod_type]
  exact sum_congr rfl (fun j _ => by rw [Fintype.sum_bool,add_comm])

omit [Fintype I] in
lemma events (R : I → I → Prop) (g : V → I) (m d : ℕ) :
    (univ : Finset (Deals V d m)).filter (succeeds R g) =
      hits (Slots m) (g ∘ (Prod.fst : V × Fin d → V)) (allowed R) := by
  ext e
  simp only [hits,mem_filter,mem_univ,true_and]
  exact Iff.rfl

lemma project (R : I → I → Prop) (g : V → I) (h : Fintype.card V*d = 2*m) :
    prob (d:=d) (m:=m) (succeeds R g) =
      (((slice (Slots m) (fun i => freq g i*d)).filter (allowed R)).card:ℝ) /
      (slice (Slots m) (fun i => freq g i*d)).card := by
  have he := fraction (g ∘ Prod.fst) (allowed R) (Fintype.equivOfCardEq (size h))
  rw [stubs,slots] at he
  rw [prob,count h,events]
  exact he

end SlotsBF50
#print axioms SlotsBF50.project
