module
public import Reduce118

@[expose] public section

/-! The two balanced counts refer to one random variable. For each
fixed ordering of the ports, the paired count counts ordered pairs of
accepted assignments, including pairs with identical coordinates. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 280000

variable {V J : Type} [Fintype V] {d q : ℕ}

def balancedCount118 (e : J × Bool ≃ V × Fin d) (σ : Equiv.Perm (V × Fin d))
    (q : ℕ) (ε : ℝ) : ℝ :=
  (univ.filter fun c : V → Fin q =>
    decorate115 e σ c ∈ singleSet115 V d q (balancedOne118 d q ε)).card

theorem emp_row118 (c : V → Cell q) (i : Fin q) :
    (∑ j, emp115 c (i,j)) = emp115 (fun v => (c v).1) i := by
  simp only [emp115,hist115,←sum_boole,←sum_div]
  rw [sum_comm]
  refine congrArg (fun s : ℝ => s / Fintype.card V) (sum_congr rfl fun v _ => ?_)
  by_cases h : (c v).1 = i <;> simp [Prod.ext_iff,h]

theorem emp_col118 (c : V → Cell q) (j : Fin q) :
    (∑ i, emp115 c (i,j)) = emp115 (fun v => (c v).2) j := by
  simp only [emp115,hist115,←sum_boole,←sum_div]
  rw [sum_comm]
  refine congrArg (fun s : ℝ => s / Fintype.card V) (sum_congr rfl fun v _ => ?_)
  by_cases h : (c v).2 = j <;> simp [Prod.ext_iff,h]

variable (e : J × Bool ≃ V × Fin d) (σ : Equiv.Perm (V × Fin d))

theorem balanced_pair118 (c : V → Cell q) (ε : ℝ) :
    decorate115 e σ c ∈ pairedSet115 V d q (balancedTwo118 d q ε) ↔
      decorate115 e σ (fun v => (c v).1) ∈ singleSet115 V d q (balancedOne118 d q ε) ∧
      decorate115 e σ (fun v => (c v).2) ∈ singleSet115 V d q (balancedOne118 d q ε) := by
  let x := decorate115 e σ (fun v => (c v).1)
  let y := decorate115 e σ (fun v => (c v).2)
  have hv (v : V) :
      valid (decorate115 e σ c v).1 (decorate115 e σ c v).2 ↔
      validOne114 (x v).1 (x v).2 ∧ validOne114 (y v).1 (y v).2 :=
    valid_join111 (c v) (x v).2 (y v).2
  have hb : pairedData115 (decorate115 e σ c) ∈ balancedTwo118 d q ε ↔
      singleData115 x ∈ balancedOne118 d q ε ∧ singleData115 y ∈ balancedOne118 d q ε := by
    change ((∀ i, |(∑ j, emp115 c (i,j)) - 1/(q:ℝ)| < ε) ∧
      (∀ j, |(∑ i, emp115 c (i,j)) - 1/(q:ℝ)| < ε)) ↔ _
    simp only [emp_row118,emp_col118]
    rfl
  simp only [pairedSet115,singleSet115,mem_filter,mem_univ,true_and,hv,hb,forall_and]
  exact and_and_and_comm


end PaperB.Overlap107
#print axioms PaperB.Overlap107.emp_row118
#print axioms PaperB.Overlap107.emp_col118
#print axioms PaperB.Overlap107.balanced_pair118
