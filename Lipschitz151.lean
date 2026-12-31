module
public import Main149

@[expose] public section

/-! Bound propagation of a Hamming perturbation by counting disagreements over neighbours, without a lower bound on the lists. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {V C : Type} [Fintype V] [Fintype C] {G : Network V} {d : ℕ}

theorem draw151
    {L : ℝ} (hL : 0 ≤ L) {f : G.State C → ℝ} (hf : lip139 L f)
    (s t : G.State C) (x : V) :
    |G.draw x f s - G.draw x f t| ≤
      L * (ham139 s t - miss139 s t x) + L * (diff139 s t x) := by
  rw [←div_one (diff139 s t x)]
  exact average139 (G.legal x s) (G.legal x t)
    (fun a => f (G.paint x s a)) (fun a => f (G.paint x t a)) hL zero_lt_one
    (by exact_mod_cast (Nat.cast_pos.mp (G.size_pos x s) : 1 ≤ (G.legal x s).card))
    (by exact_mod_cast (Nat.cast_pos.mp (G.size_pos x t) : 1 ≤ (G.legal x t).card)) (legal_diff139 s t x)
    ((legal_diff139 t s x).trans_eq (diff_symm139 t s x))
    (fun a ha hb => by
      have hh := hf (G.paint x s a) (G.paint x t a)
      rw [ham_paint139 ha hb,ite_eq_left rfl,add_zero] at hh
      exact hh)
    (fun a ha b hb => by
      refine (hf _ _).trans ?_
      rw [ham_paint139 ha hb,mul_add]
      exact add_le_add le_rfl (mul_le_of_le_one_right hL (by split <;> norm_num)))


theorem expand151 (hn : 0 < Fintype.card V) (hr : ∀ x, (G.nb x).card = d)
    {f : G.State C → ℝ} (hf : lip139 1 f) (k : ℕ) :
    lip139 ((1+(d:ℝ)/Fintype.card V)^k) (G.heat^[k] f) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [Function.iterate_succ_apply',pow_succ']
    intro s t
    let L := (1+(d:ℝ)/Fintype.card V)^k
    have hp : 0 < (Fintype.card V:ℝ) := by exact_mod_cast hn
    have hL : 0 ≤ L := by unfold L; positivity
    have h := (abs_sum_le_sum_abs _ (univ : Finset V)).trans
      (sum_le_sum fun x _ => draw151 hL ih s t x)
    rw [sum_sub_distrib,sum_add_distrib,←mul_sum,←mul_sum,sum_sub_distrib,
      sum_const,nsmul_eq_mul,card_univ,diff_sum139 hr] at h
    rw [Network.heat,Network.heat,←sub_div,abs_div,abs_of_pos hp]
    apply le_trans (div_le_div_of_nonneg_right h hp.le)
    change (L*((Fintype.card V:ℝ)*ham139 s t-ham139 s t) +
      L*(d*ham139 s t))/Fintype.card V ≤ (1+(d:ℝ)/Fintype.card V)*L*ham139 s t
    field_simp
    linarith only [mul_nonneg hL (ham_nn139 s t)]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.draw151
#print axioms PaperB.Overlap107.expand151
