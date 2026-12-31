module
public import MarginU50

@[expose] public section

/-! Combine the two tests with the pointwise prediction argument.
All sums use the counting measure. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Rare44 Redraw48
open Roots50 AtomBudget50 ObserveU50 HighU50 Column50 TestU50
namespace ReduceU50
set_option maxHeartbeats 2200000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {x : V} {ℓ K R : ℝ}

lemma combine {a b e d D B T U Y X M : ℝ} (ha : 0 < a) (hb : a ≤ b)
    (he : 2*e ≤ a) (hd : 0 ≤ d) (hD : 0 ≤ D) (hm : 0 ≤ M)
    (h1 : B ≤ 2*Y + (T-U) + X)
    (h2 : 10^7 * b * (T-U) ≤ 4*(10^4 * b + e)*M + 4*d*D)
    (h3 : a^2 * X ≤ (a^2/128) * M + a * (9*d*D)) :
    a*B ≤ a * (2*Y + M/64) + 13*d*D := by
  have h4 : a * X ≤ a/128*M + 9*d*D := by
    apply le_of_mul_le_mul_left _ ha
    linarith only [h3]
  have h5 : 10^7 * b * ((T-U)-M/128) ≤ 4*d*D := by
    have hp : 4*(10^4*b+e) ≤ 10^7*b/128 := by linarith
    linarith only [h2,mul_le_mul_of_nonneg_right hp hm]
  have h6 : a * ((T-U)-M/128) ≤ 4*d*D := by
    rcases le_total 0 ((T-U)-M/128) with h|h
    · exact (mul_le_mul_of_nonneg_right (by linarith : a ≤ 10^7*b) h).trans h5
    exact (mul_nonpos_of_nonneg_of_nonpos ha.le h).trans (by positivity)
  linarith only [mul_le_mul_of_nonneg_left h1 ha.le,h4,h6]

variable (H : Frame45.Frame G L ℓ K) (hR : 1 ≤ R) (hc : 2 * cap R ≤ ℓ)
    (h : Induced G A) (hb : Centred45.residual A (exp ℓ))
    (hn : exp ℓ ^ 6 ≤ Fintype.card V) (hi : Classes A ℓ)
include H hR hc h hb hn hi

theorem test (x : V) (F : LState G L → ℝ) :
    rate V ℓ * part F (fun t => ¬Budget R ℓ t) ≤
      rate V ℓ * (2 * part F (fun t => ¬Data R ℓ x t) + normSq F/64) +
      13 * exp ℓ * CostU50.cost x F := by
  obtain ⟨ha,hb',he,hm⟩ := MarginU50.margins H.min hn
  refine combine ha hb' he (exp_pos _).le (CostU50.nonneg x F) (normSq_nn F)
    (TestU50.split H hR hc h hb x F) (ObserveU50.modest H x R F) ?_
  exact (ObserveU50.colours H h hi x R F he).trans
    (add_le_add (mul_le_mul_of_nonneg_right hm (normSq_nn F)) le_rfl)

def ordinary (G : Network V) (L : V → Finset C) (R ℓ : ℝ) (x : V) :=
  mass (fun s : LState G L => ¬Data R ℓ x s) ≤ 1/64 * Fintype.card (LState G L)

def weighted (u R ℓ : ℝ) (f : LState G L → ℝ) :=
  ∑ x, ∑ i : ↥(L x), part (Rates49.field (x:=x) (i:=i) u f) (fun s => ¬Data R ℓ x s)

theorem unmarked (x : V) (he : ordinary G L R ℓ x) : BudgetFlow50.ordinary G L R ℓ := by
  have ht := test H hR hc h hb hn hi x (fun _ => 1)
  rw [CostU50.constant,mul_zero,add_zero] at ht
  have hp := le_of_mul_le_mul_left ht (MarginU50.margins H.min hn).1
  simp only [part,one_pow,one_mul,normSq,sum_const,card_univ,nsmul_eq_mul,mul_one] at hp
  unfold ordinary mass at he
  unfold BudgetFlow50.ordinary mass
  linarith only [he,hp,Nat.cast_nonneg (α:=ℝ) (Fintype.card (LState G L))]

theorem aggregate (hban : ∀ y, ((univ \ L y).card : ℝ) + 1 ≤ ℓ^2)
    {u : ℝ} (hu : 1 ≤ u) (f : LState G L → ℝ) :
    rate V ℓ * BudgetFlow50.weighted u R ℓ f ≤
      rate V ℓ * (2 * weighted u R ℓ f + Rates49.energy u f /64) +
      13 * exp ℓ * (2*u * Derivative49.form u f (fun _ _ => 1)) := by
  have ht := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun i _ =>
    (test (Moves49.frame H hban x i) hR hc h hb hn hi x (Rates49.field u f)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (CostU50.field hu (Rates49.field (x:=x) (i:=i) u f)) (by positivity)))
  simp only [sum_add_distrib,← mul_sum,← sum_div,Rates49.total] at ht
  simp only [Derivative49.form,one_mul]
  exact ht

end ReduceU50
#print axioms ReduceU50.test
#print axioms ReduceU50.unmarked
#print axioms ReduceU50.aggregate
