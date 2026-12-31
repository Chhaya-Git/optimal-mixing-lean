module
public import Main152

@[expose] public section

/-! Two finite-state formulas for total variation. At each starting state
the event comprising precisely the nonnegative discrepancies attains the
half-sum of absolute discrepancies. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Flags.Secant

theorem positive_half153 {Ω : Type} [Fintype Ω] (f : Ω → ℝ)
    (hz : ∑ y, f y = 0) :
    (∑ y ∈ univ.filter (fun y => 0 ≤ f y), f y) = (∑ y, |f y|)/2 := by
  have hs (y : Ω) : (if 0 ≤ f y then f y else 0) * 2 = |f y| + f y := by
    split
    · next h => rw [abs_of_nonneg h]; ring
    · next h => rw [abs_of_neg (lt_of_not_ge h)]; ring
  rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0),sum_filter,sum_mul]
  simp only [hs,sum_add_distrib,hz,add_zero]

theorem event_half153 {Ω : Type} [Fintype Ω] (f : Ω → ℝ)
    (hz : ∑ y, f y = 0) (A : Finset Ω) :
    |∑ y ∈ A, f y| ≤ (∑ y, |f y|)/2 := by
  have hc : (∑ y ∈ Aᶜ, f y) = -(∑ y ∈ A, f y) :=
    eq_neg_of_add_eq_zero_left ((add_comm _ _).trans ((sum_add_sum_compl A f).trans hz))
  have h := abs_sum_le_sum_abs f Aᶜ
  rw [hc,abs_neg] at h
  rw [← sum_add_sum_compl A (fun y => |f y|)]
  linarith only [h,abs_sum_le_sum_abs f A]

variable {V : Type} [Fintype V] {G : Network V} {q k : ℕ} {η : ℝ}

open scoped PaperB.ComparedNumerals in
def half153 (x : G.State (Fin q)) (k : ℕ) : ℝ :=
  (∑ y, |G.heat^[k] (atom139 y) x - G.uniform y|)/2

theorem row_mass153 (hn : 0 < Fintype.card V) (x : G.State (Fin q)) (k : ℕ) :
    (∑ y, G.heat^[k] (atom139 y) x) = 1 := by
  let _ : Nonempty V := Fintype.card_pos_iff.mp hn
  have hstep := Walk.step_one G.uniform_pos (G.siteLaw (Fin q) 0)
  rw [G.step_eq] at hstep
  have hflag : flag139 (univ : Finset (G.State (Fin q))) = fun _ => 1 := by
    funext t
    simp only [flag139,mem_univ,ite_true]
  rw [← expansion139 univ x k,hflag,Function.iterate_fixed hstep k]

theorem centered_row153 (hn : 0 < Fintype.card V) (x : G.State (Fin q)) (k : ℕ) :
    (∑ y, (G.heat^[k] (atom139 y) x - G.uniform y)) = 0 := by
  let _ : Nonempty (G.State (Fin q)) := ⟨x⟩
  rw [sum_sub_distrib,row_mass153 hn x k,G.uniform_sum,sub_self]

theorem tv_iff153 (hn : 0 < Fintype.card V) :
    tv151 G q η k ↔ ∀ x : G.State (Fin q), half153 x k ≤ η := by
  constructor
  · intro h x
    let f (y : G.State (Fin q)) := G.heat^[k] (atom139 y) x - G.uniform y
    have hu := h x (univ.filter fun y => 0 ≤ f y)
    rw [expansion139,←sum_sub_distrib] at hu
    exact (positive_half153 f (centered_row153 hn x k)).symm.le.trans (abs_le.mp hu).2
  · intro h x A
    rw [expansion139,←sum_sub_distrib]
    exact (event_half153 _ (centered_row153 hn x k) A).trans (h x)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.positive_half153
#print axioms PaperB.Overlap107.event_half153
#print axioms PaperB.Overlap107.row_mass153
#print axioms PaperB.Overlap107.centered_row153
#print axioms PaperB.Overlap107.tv_iff153
