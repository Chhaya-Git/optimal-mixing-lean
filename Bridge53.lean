module
public import Join53

@[expose] public section

noncomputable section
open scoped Classical
open Finset PaperB
namespace Star53
set_option maxHeartbeats 1300000
variable {V : Type*} [Fintype V] {G : Network V}


open Independent44 Lift52 Rates49
variable {C : Type*} [Fintype C] {L : V → Finset C}
variable (f : LState G L → ℝ) (u b : ℝ) (i : C) (t : LState G L)
abbrev Space (i : C) (t : LState G L) := {I : Finset V // good i t I}
def mass (b : ℝ) (i : C) (t : LState G L) (I : Space i t) := weight b t I.1
def act (b : ℝ) (t : LState G L) (x : V) := actRate b x t
def value (I : Space i t) := lifted f u b i t I.1

lemma field_J (hb : 0 < b) :
    av b i t (J f u i) =
      mean (mass b i t) (fun I => edges G (prod (act b t) (fun x _ => value f u b i t I x))) := by
  refine sum_congr rfl fun I _ => ?_
  rw [local_J f u hb I.2]
  refine congrArg (_ * ·) (sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => ?_)))
  unfold value prod act
  ring

lemma field_E (hb : 0 < b) :
    av b i t (E f u b i) = mean (mass b i t) (fun I => energy (act b t) (value f u b i t I)) := by
  refine sum_congr rfl fun I _ => ?_
  rw [local_E f u hb I.2]
  rfl

def Diff (w : V → V → ℝ) (I : Space i t) := ∑ x, ∑ y ∈ univ.erase x, w x y *
    (act b t x * act b t y * jump i t (lifted f u b i t) I.1 x y ^ 2)

lemma field_H (hb : 0 < b) (w : V → V → ℝ) :
    av b i t (H f u b w i) = mean (mass b i t) (Diff f u b i t w) := by
  refine sum_congr rfl fun I _ => ?_
  rw [local_H f u hb I.2]
  rfl
end Star53
