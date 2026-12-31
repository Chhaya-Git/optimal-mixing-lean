module
public import Spread151

@[expose] public section

/-! The update removes a discrepancy at its own site before the new
one is sampled. A common lower bound on legal-list sizes controls the
cost of creating a new discrepancy. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1600000
variable {V C : Type} [Fintype V] [Fintype C] {G : Network V} {q d : ℕ}

private theorem list_draw151 {m L : ℝ} (hm : 0 < m)
    (hs : ∀ (s : G.State C) x, m ≤ ((G.legal x s).card:ℝ))
    (hL : 0 ≤ L) {f : G.State C → ℝ} (hf : lip139 L f)
    (s t : G.State C) (x : V) :
    |G.draw x f s - G.draw x f t| ≤
      L * (ham139 s t - miss139 s t x) + L * (diff139 s t x / m) :=
  average139 (G.legal x s) (G.legal x t)
    (fun a => f (G.paint x s a)) (fun a => f (G.paint x t a)) hL hm
    (hs s x) (hs t x) (legal_diff139 s t x)
    ((legal_diff139 t s x).trans_eq (diff_symm139 t s x))
    (fun a ha hb => by
      have hh := hf (G.paint x s a) (G.paint x t a)
      rw [ham_paint139 ha hb,ite_eq_left rfl,add_zero] at hh
      exact hh)
    (fun a ha b hb => by
      refine (hf _ _).trans ?_
      rw [ham_paint139 ha hb,mul_add]
      exact add_le_add le_rfl (mul_le_of_le_one_right hL (by split <;> norm_num)))

/-- Any common list bound m allows the growth exponent max(0, d/m−1). -/
theorem list_expand151 (hn : 0 < Fintype.card V) (hr : ∀ x, (G.nb x).card = d)
    {m b : ℝ} (hm : 0 < m) (hs : ∀ (s : G.State C) x, m ≤ ((G.legal x s).card:ℝ))
    (hb : 0 ≤ b) (hd : (d:ℝ) ≤ (1+b)*m)
    {f : G.State C → ℝ} (hf : lip139 1 f) (k : ℕ) :
    lip139 ((1+b/Fintype.card V)^k) (G.heat^[k] f) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [Function.iterate_succ_apply',pow_succ']
    intro s t
    let L := (1+b/Fintype.card V)^k
    have hp : 0 < (Fintype.card V:ℝ) := by exact_mod_cast hn
    have hL : 0 ≤ L := by unfold L; positivity
    have h := (abs_sum_le_sum_abs _ (univ : Finset V)).trans
      (sum_le_sum fun x _ => list_draw151 hm hs hL ih s t x)
    rw [sum_sub_distrib,sum_add_distrib,←mul_sum,←mul_sum,sum_sub_distrib,
      sum_const,nsmul_eq_mul,card_univ,←sum_div,diff_sum139 hr] at h
    rw [Network.heat,Network.heat,←sub_div,abs_div,abs_of_pos hp]
    apply le_trans (div_le_div_of_nonneg_right h hp.le)
    change (L*((Fintype.card V:ℝ)*ham139 s t-ham139 s t) +
      L*(d*ham139 s t/m))/Fintype.card V ≤ (1+b/Fintype.card V)*L*ham139 s t
    have hd' := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right ((div_le_iff₀ hm).mpr hd) (ham_nn139 s t)) hL
    rw [div_mul_eq_mul_div] at hd'
    rw [div_le_iff₀ hp,mul_right_comm,mul_right_comm (1+b/(Fintype.card V:ℝ)) L,
      add_mul,div_mul_cancel₀ _ hp.ne']
    linarith only [hd']

theorem sharp_expand151 (hn : 0 < Fintype.card V) (hr : ∀ x, (G.nb x).card = d)
    {f : G.State (Fin q) → ℝ} (hf : lip139 1 f) (k : ℕ) :
    lip139 ((1+((if 2*d ≤ q then 0 else d-1 : ℕ):ℝ)/Fintype.card V)^k) (G.heat^[k] f) := by
  let m := max (1:ℝ) ((q:ℝ)-d)
  have hm : 0 < m := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hs (s : G.State (Fin q)) (x : V) : m ≤ ((G.legal x s).card:ℝ) := by
    refine max_le ?_ ?_
    · exact_mod_cast (Nat.cast_pos.mp (G.size_pos x s) : 1 ≤ (G.legal x s).card)
    · simpa only [Fintype.card_fin] using legal_size139 hr s x
  apply list_expand151 hn hr hm hs (Nat.cast_nonneg _) _ hf
  split
  · next h =>
      rw [Nat.cast_zero,add_zero,one_mul]
      apply le_trans _ (le_max_right _ _)
      exact le_sub_iff_add_le.mpr (by exact_mod_cast (show d+d ≤ q by omega))
  next h =>
    have hd : 1 ≤ d := by omega
    rw [Nat.cast_sub hd,Nat.cast_one,add_sub_cancel]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (le_max_left _ _)

theorem sharp_spread151 (hn : 0 < Fintype.card V) (hr : ∀ x, (G.nb x).card = d)
    {f : G.State (Fin q) → ℝ} (hf : lip139 1 f) (k : ℕ) (x : G.State (Fin q)) :
    G.heat^[k] (fun y => f y ^ 2) x - (G.heat^[k] f x)^2 ≤
      (k:ℝ) * ((1+((if 2*d ≤ q then 0 else d-1 : ℕ):ℝ)/Fintype.card V)^k)^2 :=
  spread_of151 hn (le_add_of_nonneg_right (by positivity)) (sharp_expand151 hn hr hf) k x

end PaperB.Overlap107
#print axioms PaperB.Overlap107.list_expand151
#print axioms PaperB.Overlap107.sharp_expand151
#print axioms PaperB.Overlap107.sharp_spread151
