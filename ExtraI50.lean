module
public import CountI50

@[expose] public section

/-! The probability of one more prescribed edge includes the residual degree at its first endpoint. -/
noncomputable section
open scoped Classical
open Finset Real PaperB EdgesT50 GraphY50 DegreeY50 SliceY50
namespace ExtraI50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {D F : Links V} {G : Network V}
  {T A B : Finset V} {a b x y z w v : V} {d n : ℕ}

open CountI50 EnsembleY50

def contains (F : Links V) (G : Network V) := F ⊆ encode G

lemma ratio (d : ℕ) (F : Links V) :
    uniform d (contains F) = (↑(completions d F).card:ℝ)/(SliceY50.regular V d).card := by
  rw [uniform,EnsembleY50.card,EnsembleY50.count,completions]
  have he : (SliceY50.regular V d).filter (fun D => contains F (graphOf D)) =
      (SliceY50.regular V d).filter (fun D => F ⊆ D) := by
    refine filter_congr fun D hD => ?_
    rw [contains,recover (SliceY50.mem.mp hD).1]
  rw [he]

theorem step (he : key a b ∉ F) (hd : 0 < d) (hn : 8*(d+1) ≤ Fintype.card V)
    (hm : 4*F.card ≤ Fintype.card V*d) :
    uniform d (contains (insert (key a b) F)) ≤
      4*(↑(d-deg F a):ℝ)/Fintype.card V * uniform d (contains F) := by
  rw [ratio,ratio,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hu : (Fintype.card V:ℝ)*d ≤ 4*TicketsI50.tickets (Fintype.card V) d F.card :=
    by exact_mod_cast TicketsI50.budget hn hm
  have ht := CountI50.compare he d
  rw [Nat.cast_mul] at ht
  have hp : 0 < (Fintype.card V:ℝ) := by exact_mod_cast (show 0 < Fintype.card V by omega)
  have hd' : 0 < (d:ℝ) := by positivity
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  apply le_of_mul_le_mul_right _ hd'
  linarith only [ht,mul_le_mul_of_nonneg_right hu
    (Nat.cast_nonneg (α:=ℝ) (completions d (insert (key a b) F)).card)]

end ExtraI50
#print axioms ExtraI50.ratio
#print axioms ExtraI50.step
