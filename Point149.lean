module
public import Fibre149
public import Herbst149
public import Path149

@[expose] public section

/-! From the logarithmic Sobolev inequality to an upper deviation at every atom. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Flags Results110
variable {V : Type} [Fintype V] {G : Network V} {q d : ℕ} [Nonempty (Fin q)]

theorem point149 (h : LS G d q) (hd : 0 ≤ coefficient d)
    (F : G.State (Fin q) → ℝ)
    (hf : ∀ (v : V) (s t : G.State (Fin q)), G.pin {v} s = G.pin {v} t → |F s-F t| ≤ 1)
    (x : G.State (Fin q)) (t : ℝ) (ht : 0 < t) :
    t * (F x - tot G.uniform F) ≤
      Fintype.card V * log q + coefficient d * Fintype.card V / 4 * t^2 := by
  let _ : Nonempty (G.State (Fin q)) := ⟨x⟩
  have hh : ∀ u : ℝ, ent G.uniform (fun s => exp (u * F s)) ≤
      coefficient d * Fintype.card V / 4 * u^2 * tot G.uniform (fun s => exp (u * F s)) := by
    intro u
    have hh := (h (fun s => exp (u * F s / 2))).trans
      (mul_le_mul_of_nonneg_left (fibre149 F hf u) hd)
    simp only [sq (exp _),←exp_add,add_halves] at hh
    exact hh.trans_eq (by ring)
  have hu := herbst149 G.uniform F G.uniform_pos G.uniform_sum hh t ht
  have hat := G.atom x
  rw [Fintype.card_fin] at hat
  have hx : exp (-(Fintype.card V * log q) + t * F x) ≤
      tot G.uniform (fun s => exp (t * F s)) := by
    rw [exp_add]
    exact (mul_le_mul_of_nonneg_right hat (exp_pos _).le).trans
      (single_le_sum (f:=fun y => G.uniform y * exp (t * F y))
        (fun y _ => mul_nonneg (G.uniform_pos y).le (exp_pos _).le) (mem_univ x))
  have hl := (log_le_log (exp_pos _) hx).trans hu
  rw [log_exp] at hl
  linarith only [hl]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.point149
