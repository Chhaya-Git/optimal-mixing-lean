module
public import ScheduleR50
public import ConditionY50
public import UnionH50

@[expose] public section

/-! Transfer a grid of tests allowing extra bans to the original uniform
regular graph. The palette, threshold and tolerances may vary by test. -/
noncomputable section
namespace PaperB.Exposure100
open Finset Real EnsembleY50 WitnessR50
variable {V C I : Type*} [Fintype V] [Fintype C]
    {d m : ℕ} {r H z : ℝ}

theorem regular (hd : 16 ≤ d) (hn : d < Fintype.card V)
    (hm : Even (Fintype.card V*d)) (hq : Fintype.card C ≤ d)
    (L : ScheduleR50.rule (Fintype.card V) (Fintype.card C) m d r H z) :
    uniform d (fun G : Network V => Bad G C m d r H z) ≤
      exp (-2*Fintype.card V*log d) := by
  let _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨A,R,hL,he⟩ := L
  have hd' : (8:ℝ) ≤ d := by exact_mod_cast (by omega : 8 ≤ d)
  refine (ConditionY50.transfer hd hn hm _).trans
    ((mul_le_mul_of_nonneg_left (SmallR50.rare hL hd' (Nat.cast_le.mpr hq) he)
      (exp_pos _).le).trans_eq ?_)
  rw [SmallR50.margin,← exp_add]
  congr 1
  ring

theorem family (hd : 16 ≤ d) (hn : d < Fintype.card V)
    (hm : Even (Fintype.card V*d)) (J : Finset I) (p k : I → ℕ) (r H z : I → ℝ)
    (hp : ∀ j ∈ J, p j ≤ d)
    (L : ∀ j ∈ J, ScheduleR50.rule (Fintype.card V) (p j) (k j) d (r j) (H j) (z j)) :
    uniform d (fun G : Network V =>
      ∃ j ∈ J, Bad G (Fin (p j)) (k j) d (r j) (H j) (z j)) ≤
      J.card*exp (-2*Fintype.card V*log d) := by
  refine (UnionH50.union d J (fun j G => Bad G (Fin (p j)) (k j) d (r j) (H j) (z j))
    (fun _ h => h)).trans ?_
  have each (j : I) (hj : j ∈ J) :
      uniform d (fun G : Network V => Bad G (Fin (p j)) (k j) d (r j) (H j) (z j)) ≤
        exp (-2*Fintype.card V*log d) :=
    regular hd hn hm (by simpa only [Fintype.card_fin] using hp j hj)
      (by simpa only [Fintype.card_fin] using L j hj)
  exact (sum_le_sum each).trans_eq (by rw [sum_const,nsmul_eq_mul])

end PaperB.Exposure100
#print axioms PaperB.Exposure100.regular
#print axioms PaperB.Exposure100.family

