module
public import Split150

@[expose] public section

/-! In a finite experiment, two ways of choosing the answer to the next query
can be compared one answer at a time if both answer distributions are uniform. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107.Peel
open Finset
set_option maxHeartbeats 1800000

variable {X D R : Type} {P : Finset X} {A : Finset D} {B : Finset R}

def Fair (A : Finset D) (P : Finset X) (f : D → X) : Prop :=
  (∀ a ∈ A, f a ∈ P) ∧ ∀ x ∈ P, ∀ y ∈ P,
    ∃ u : D → D, Function.Injective u ∧
      ∀ a ∈ A, f a = x → u a ∈ A ∧ f (u a) = y

theorem Fair.size [DecidableEq X] {f : D → X} (h : Fair A P f) {x : X} (hx : x ∈ P) :
    P.card * (A.filter (fun a => f a = x)).card = A.card := by
  have le (i : X) (hi : i ∈ P) (j : X) (hj : j ∈ P) :
      (A.filter (fun a => f a = i)).card ≤ (A.filter (fun a => f a = j)).card := by
    obtain ⟨u,hu,hf⟩ := h.2 i hi j hj
    apply card_le_card_of_injOn u _ hu.injOn
    intro a ha
    obtain ⟨ha,he⟩ := mem_filter.mp ha
    exact mem_filter.mpr (hf a ha he)
  calc
    _ = ∑ i ∈ P, (A.filter (fun a => f a = i)).card := by
      rw [←smul_eq_mul,←sum_const]
      exact sum_congr rfl fun i hi => le_antisymm (le x hx i hi) (le i hi x hx)
    _ = _ := by
      exact (sum_card_fiberwise_eq_card_filter A P f).trans (congrArg card (filter_true_of_mem h.1))

theorem separate [DecidableEq X] {f : D → X} {g : R → X} {U : D → Prop} {W : R → Prop}
    (h : Fair A P f) (k : Fair B P g)
    (step : ∀ x ∈ P, ((A.filter fun a => f a = x).filter U).card *
      (B.filter fun b => g b = x).card ≤
      ((B.filter fun b => g b = x).filter W).card * (A.filter fun a => f a = x).card) :
    (A.filter U).card * B.card ≤ (B.filter W).card * A.card := by
  have cut {T : Type} {S : Finset T} {p : T → X} (hs : Fair S P p) (F : T → Prop) :
      ∑ x ∈ P, ((S.filter fun a => p a = x).filter F).card = (S.filter F).card := by
    have eq (x : X) : (S.filter (fun a => p a = x)).filter F =
        (S.filter F).filter fun a => p a = x := by
      simp only [filter_filter, and_comm]
    simp_rw [eq]
    refine (sum_card_fiberwise_eq_card_filter (S.filter F) P p).trans (congrArg card (filter_true_of_mem ?_))
    exact fun a ha => hs.1 a (mem_filter.mp ha).1
  rw [←cut h U,←cut k W,sum_mul,sum_mul]
  apply sum_le_sum
  intro x hx
  have w := Nat.mul_le_mul_left P.card (step x hx)
  rwa [mul_left_comm P.card, k.size hx, mul_left_comm P.card, h.size hx] at w

end PaperB.Overlap107.Peel
#print axioms PaperB.Overlap107.Peel.separate
