module
public import SignedNumbers101
public import Start100

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Redraw93.Signed101
open Finset Real Independent44 Rare44 Redraw48 Penalty87 Tables92
set_option maxHeartbeats 1800000

variable {V C : Type*} [Fintype V] [Fintype C]
    {G : Network V} {U : Finset V} {σ : G.State C} {x : V}
    {a : ↥(Pins50.lists G U σ x)} {ℓ : ℝ} {d : ℕ}

theorem good_cols (hl : 10^36 ≤ ℓ) (hu : ObserveU50.Classes G ℓ)
    (s : Space G U σ x a)
    (ht : ∀ j, relative (users j s) (forecast j s) <
      tolerance (Fintype.card V) (exp ℓ) ℓ) :
    columns (actual G none (masks s) (colour s)) ℓ := by
  intro j
  have hn : (0:ℝ) ≤ Fintype.card V := by positivity
  have hd : 1 ≤ exp ℓ := one_le_exp_iff.mpr (by linarith)
  have hv := (tol_limits hn hd hl).2
  by_contra! hb
  have he : 0 ≤ (Fintype.card V:ℝ)*ℓ/exp ℓ := by
    have : 0 ≤ ℓ := by linarith
    positivity
  apply not_le_of_gt ((ht j).trans_le hv)
  exact excess he (sum_nonneg fun _ _ => ind_nonneg _)
    (by rw [← mul_div_assoc,← mul_assoc]; exact users_bound hu j s) (by rw [← mul_div_assoc,← mul_assoc]; exact hb.trans_le (weight_bound j s))

theorem good_short (hL : 10^36 ≤ ℓ) (hl : 2 ≤ ℓ)
    (P : Test V C) (s : Space G U σ x a)
    (ht : relative (before P s) (after hl P s) <
      tolerance (Fintype.card V) (exp ℓ) ℓ) :
    (actual G none (masks s) (colour s)).localTest G hl (active (colour s) none)
      (P (masks s)) (1/1000) := by
  have hn : (0:ℝ) ≤ Fintype.card V := by positivity
  have hd : 1 ≤ exp ℓ := one_le_exp_iff.mpr (by linarith)
  refine accurate hn (show 0 ≤ before P s from Nat.cast_nonneg _) (after_nn hl P s)
    (Nat.cast_le.mpr (card_le_univ _)) ?_ (ht.trans_le (tol_limits hn hd hL).1)
  change after hl P s ≤ (Fintype.card V:ℝ)
  rw [after,active_all]
  refine le_trans (sum_le_sum (g:=fun _ => (1:ℝ))
    (fun _ _ => (kernel_ind _ _ _ _ _).2)) ?_
  simp

variable {q : ℕ} {σ' : G.State (Fin q)} {a' : ↥(Pins50.lists G U σ' x)}

def errors (hl : 2 ≤ ℓ) (s : Space G U σ x a) :=
  relative (before (movement G) s) (after hl (movement G) s) +
  relative (before (small G (c₃ choiceB * ℓ)) s)
    (after hl (small G (c₃ choiceB * ℓ)) s) +
  ∑ j, relative (users j s) (forecast j s)

theorem column_nn (j : Option C) (s : Space G U σ x a) :
    0 ≤ relative (users j s) (forecast j s) := by
  apply rel_nn (sum_nonneg fun _ _ => ind_nonneg _)
  exact le_trans (sum_nonneg fun _ _ => Lists.weight_nonneg _ _ _) (weight_bound j s)

theorem sparse_nn (hl : 2 ≤ ℓ) (P : Test V C) (s : Space G U σ x a) :
    0 ≤ relative (before P s) (after hl P s) :=
  rel_nn (Nat.cast_nonneg _) (after_nn hl P s)

theorem errors_nn (hl : 2 ≤ ℓ) (s : Space G U σ x a) : 0 ≤ errors hl s :=
  add_nonneg (add_nonneg (sparse_nn _ _ _) (sparse_nn _ _ _))
    (sum_nonneg fun j _ => column_nn j s)

theorem total_error (hr : ∀ v, (G.nb v).card = d) (hl : 2 ≤ ℓ)
    (F : Space G U σ x a → ℝ) :
    ∑ s, F s ^ 2 * errors hl s ≤
      2*(8*(d:ℝ)*CostU50.cost x F + 2*((d:ℝ)+1)^3 * normSq F) +
      (Fintype.card (Option C):ℝ)*(8*CostU50.cost x F + 2*((d:ℝ)+1)*normSq F) := by
  unfold errors
  simp_rw [show ∀ x y z t : ℝ, x * (y + z + t) = x*y+x*z+x*t from fun x y z t => by ring, mul_sum,sum_add_distrib]
  rw [sum_comm (f:=fun s j => F s ^ 2 * relative (users j s) (forecast j s))]
  rw [two_mul (8*(d:ℝ)*CostU50.cost x F + 2*((d:ℝ)+1)^3 * normSq F)]
  refine add_le_add (add_le_add (movement_bound hr hl F) (small_bound hr hl _ F)) ?_
  have hc := sum_le_sum (s:=univ) fun j _ => column_bound hr j F
  rw [sum_const,card_univ,nsmul_eq_mul] at hc
  exact hc

end PaperB.Redraw93.Signed101
#print axioms PaperB.Redraw93.Signed101.good_cols
#print axioms PaperB.Redraw93.Signed101.good_short
#print axioms PaperB.Redraw93.Signed101.total_error
