module
public import Trace116

@[expose] public section

/-! Positive trace of every power of length at least two. A walk can
return in two or three steps, and two returns can be concatenated. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1600000
variable {d q : ℕ} {θ ℓ r : ℝ} {i j k l : Fin q}

theorem jump_pos116 (ha : 0 < base116 q θ) (hb : 0 < base116 q θ+θ) (i k : Fin q) :
    0 < jump116 θ i k := by
  unfold jump116
  split
  · exact hb
  rwa [add_zero]

theorem entry_nn116 (ha : 0 < base116 q θ) (hb : 0 < base116 q θ+θ)
    (n : ℕ) (a b : Cell q) : 0 ≤ (trans116 q θ ^ n) a b := by
  induction n generalizing a b with
  | zero =>
    rw [pow_zero,Matrix.one_apply]
    split <;> norm_num
  | succ n ih =>
    rw [pow_succ,Matrix.mul_apply]
    apply sum_nonneg
    intro c _
    apply mul_nonneg (ih a c)
    exact ite_nonneg (jump_pos116 ha hb c.1 b.2).le le_rfl

theorem return_pos116 (hq : 3 ≤ q) (ha : 0 < base116 q θ) (hb : 0 < base116 q θ+θ)
    {n : ℕ} (hn : 2 ≤ n) (h : i ≠ j) : 0 < (trans116 q θ ^ n) (i,j) (i,j) := by
  have h2 : 0 < (trans116 q θ ^ 2) (i,j) (i,j) := by
    rw [return116 _ h]
    exact pow_pos hb _
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases he : n = 2
    · rwa [he]
    by_cases hh : n = 3
    · have hq' : (3:ℝ) ≤ q := by exact_mod_cast hq
      rw [hh,three116 _ h]
      exact mul_pos (by linarith) (pow_pos ha _)
    have hp := ih (n-2) (by omega) (by omega)
    rw [←Nat.sub_add_cancel hn,pow_add,Matrix.mul_apply]
    exact sum_pos' (fun b _ => mul_nonneg (entry_nn116 ha hb _ _ _) (entry_nn116 ha hb _ _ _))
      ⟨(i,j),mem_univ _,mul_pos hp h2⟩

theorem trace_pos116 (hq : 3 ≤ q) (ha : 0 < base116 q θ) (hb : 0 < base116 q θ+θ)
    {n : ℕ} (hn : 2 ≤ n) : 0 < 1+delta116 q θ n := by
  rw [delta116,add_comm,sub_add_cancel]
  let i : Fin q := ⟨0,by omega⟩
  let j : Fin q := ⟨1,by omega⟩
  have hij : i ≠ j := by simp [i,j]
  change 0 < ∑ a : Cell q, (trans116 q θ ^ n) a a
  exact sum_pos' (fun a _ => entry_nn116 ha hb _ _ _)
    ⟨(i,j),mem_univ _,return_pos116 hq ha hb hn hij⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.entry_nn116
#print axioms PaperB.Overlap107.return_pos116
#print axioms PaperB.Overlap107.trace_pos116
