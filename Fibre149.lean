module
public import Main147

@[expose] public section

/-! A unit oscillation on each single-site fibre suffices for the exponential
test estimate, for either sign of the exponent. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real Flags Flags.Secant
set_option maxHeartbeats 1600000
variable {V : Type} [Fintype V] {G : Network V} {q : ℕ}

private theorem exp_fibre149 {a b c : ℝ} (h : |a-b| ≤ 1)
    (hle : exp (c*b/2) ≤ exp (c*a/2)) :
    (exp (c*a/2) - exp (c*b/2))^2 ≤ c^2/4 * exp (c*a) := by
  have hm : c*a/2 - c*b/2 ≤ |c|/2 := by
    have he := mul_le_mul_of_nonneg_left h (abs_nonneg c)
    rw [←abs_mul,mul_one] at he
    linarith only [(le_abs_self _).trans he]
  have hh : exp (c*a/2) - exp (c*b/2) ≤ |c|/2 * exp (c*a/2) := by
    have h1 : 1 - |c|/2 ≤ exp (c*b/2 - c*a/2) :=
      le_trans (by linarith only [hm]) (Real.add_one_le_exp _)
    rw [exp_sub, le_div_iff₀ (exp_pos _)] at h1
    linarith only [h1]
  refine (pow_le_pow_left₀ (sub_nonneg.mpr hle) hh 2).trans_eq ?_
  rw [mul_pow, div_pow, sq_abs, sq (exp _), ← exp_add, add_halves]
  norm_num

private theorem bound_site149 (v : V) (f g : G.State (Fin q) → ℝ)
    (hg : ∀ s t, G.pin {v} s = G.pin {v} t → g s = g t) :
    (∑ s, G.uniform s * (f s - G.draw v f s)^2) ≤ mass G.uniform (fun s => f s - g s) := by
  let X := G.siteLaw (Fin q) 0 v
  have hp := Walk.projection G.uniform_pos X (fun s => f s - g s)
  have hn := Chain.mass_nn G.uniform G.uniform_pos (X.avg G.uniform (fun s => f s - g s))
  have hc (s) : X.avg G.uniform (fun s => f s - g s) s = G.draw v f s - g s := by
    have he : G.draw v g s = g s := by
      rw [←G.avg_draw 0]
      exact X.fixed G.uniform G.uniform_pos g hg s
    have hs : G.draw v (fun t => f t - g t) s = G.draw v f s - G.draw v g s := by
      simp only [Network.draw,sum_sub_distrib,sub_div]
    exact (G.avg_draw 0 v _ s).trans (hs.trans (congrArg (G.draw v f s - ·) he))
  have hr := le_trans (le_add_of_nonneg_left hn) hp.le
  simpa only [hc, sub_sub_sub_cancel_right] using hr

theorem fibre149 (F : G.State (Fin q) → ℝ)
    (hf : ∀ (v : V) (s t : G.State (Fin q)), G.pin {v} s = G.pin {v} t → |F s-F t| ≤ 1)
    (lam : ℝ) :
    cost144 G (fun s => exp (lam * F s / 2)) ≤
      Fintype.card V * (lam^2/4) * tot G.uniform (fun s => exp (lam * F s)) := by
  let f (s : G.State (Fin q)) := exp (lam * F s / 2)
  rw [mul_assoc, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine sum_le_sum fun v _ => ?_
  have hm (s : G.State (Fin q)) :
      ∃ u, G.pin {v} s = G.pin {v} u ∧ ∀ t, G.pin {v} s = G.pin {v} t → f u ≤ f t := by
    let T := univ.filter fun t : G.State (Fin q) => G.pin {v} s = G.pin {v} t
    have ht : T.Nonempty := ⟨s,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    obtain ⟨u,hu,hl⟩ := exists_min_image T f ht
    exact ⟨u,(mem_filter.mp hu).2,fun t he => hl t (mem_filter.mpr ⟨mem_univ _,he⟩)⟩
  choose u hu hmin using hm
  have hg (s t : G.State (Fin q)) (he : G.pin {v} s = G.pin {v} t) :
      f (u s) = f (u t) :=
    le_antisymm (hmin s (u t) (he.trans (hu t))) (hmin t (u s) (he.symm.trans (hu s)))
  apply (bound_site149 v f (fun s => f (u s)) hg).trans
  unfold mass tot
  rw [mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [mul_left_comm (lam^2/4)]
  exact mul_le_mul_of_nonneg_left
    (exp_fibre149 (hf v s (u s) (hu s)) (hmin s s rfl)) (G.uniform_pos s).le

end PaperB.Overlap107
#print axioms PaperB.Overlap107.fibre149
