module
public import Main149

@[expose] public section

/-! An observable counting matches against the initial state has zero stationary mean and unit Hamming Lipschitz constant. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Flags
variable {V : Type} [Fintype V] {G : Network V} {q k : ℕ}

def matches151 (x y : G.State (Fin q)) : ℝ :=
  ∑ v, ((if y.val v = x.val v then (1:ℝ) else 0) - 1/(q:ℝ))

theorem lip_matches151 (x : G.State (Fin q)) : lip139 1 (matches151 x) := by
  intro s t
  rw [matches151,matches151,←sum_sub_distrib,one_mul,ham139]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
  by_cases he : s.val v = t.val v
  · simp [he,miss139]
  rw [miss139,ite_eq_right he,sub_sub_sub_cancel_right]
  split_ifs <;> norm_num

theorem mean151 (x : G.State (Fin q)) : tot G.uniform (matches151 x) = 0 := by
  have h : Nonempty (G.State (Fin q)) := ⟨x⟩
  simp only [tot,matches151,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun v _ => ?_
  have hm := marginal143 h v (x.val v)
  unfold tot at hm
  simp only [mul_sub,sum_sub_distrib,←sum_mul,hm,G.uniform_sum,one_mul,sub_self]

theorem other151 (hn : 0 < Fintype.card V) (x : G.State (Fin q)) (k : ℕ) :
    ∃ y, G.heat^[k] (matches151 x) y ≤ 0 := by
  by_contra! he
  have hh : 0 < ∑ y, G.uniform y * G.heat^[k] (matches151 x) y :=
    sum_pos (fun y _ => mul_pos (G.uniform_pos y) (he y)) ⟨x,mem_univ x⟩
  rw [stationary139 hn] at hh
  exact ne_of_gt hh (mean151 x)

theorem split151 (x : G.State (Fin q)) (k : ℕ) :
    G.heat^[k] (matches151 x) x = ∑ v,
      G.heat^[k] (fun y => (if y.val v = x.val v then (1:ℝ) else 0) - 1/(q:ℝ)) x := by
  rw [expansion142]
  unfold matches151
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun v _ => (expansion142 _ x k).symm

end PaperB.Overlap107
#print axioms PaperB.Overlap107.lip_matches151
#print axioms PaperB.Overlap107.mean151
#print axioms PaperB.Overlap107.other151
#print axioms PaperB.Overlap107.split151
