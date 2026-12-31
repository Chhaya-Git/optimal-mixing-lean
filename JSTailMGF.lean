module
public import JSTailWord

@[expose] public section

/-! Exact exponential moment of a sum of independent indicator variables.
The Markov estimate allows either sign for the tilting parameter. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107.JSTail
open Real Finset
set_option maxHeartbeats 1200000
variable {A V : Type} [Fintype A] [Fintype V] [DecidableEq V] {p : A → ℝ}

def count (E : A → Prop) (w : V → A) : ℕ := (univ.filter fun v => E (w v)).card

omit [DecidableEq V] [Fintype A] in
theorem count_sum (E : A → Prop) (w : V → A) :
    (count E w : ℝ) = ∑ v, if E (w v) then (1:ℝ) else 0 := by
  rw [count,sum_boole]

theorem indicator_mgf (hp : Law p) (E : A → Prop) (t : ℝ) :
    (∑ x, p x * exp (t * (if E x then 1 else 0))) =
      1 + mass p E * (exp t - 1) := by
  conv_rhs => lhs; rw [←hp.total]
  rw [mass,sum_mul,←sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  split
  · rw [mul_one]; ring
  rw [mul_zero,exp_zero,zero_mul,add_zero,mul_one]

theorem mgf_eq (hp : Law p) (E : A → Prop) (t : ℝ) :
    (∑ w : V → A, iid118 p w * exp (t*(count E w:ℝ))) =
      (1 + mass p E * (exp t - 1))^(Fintype.card V) := by
  let f := fun x => p x * exp (t * (if E x then (1:ℝ) else 0))
  have hw (w : V → A) : iid118 p w * exp (t*(count E w:ℝ)) = ∏ v, f (w v) := by
    unfold f iid118
    rw [count_sum,mul_sum,exp_sum,prod_mul_distrib]
  rw [sum_congr rfl (fun w _ => hw w),←Fintype.prod_sum (fun _ : V => f),
    prod_const,card_univ,←indicator_mgf hp E t]

theorem mgf (hp : Law p) (E : A → Prop) (t : ℝ) :
    (∑ w : V → A, iid118 p w * exp (t*(count E w:ℝ))) ≤
      exp (Fintype.card V * (mass p E * (exp t - 1))) := by
  have he : 0 ≤ 1 + mass p E * (exp t - 1) := by
    rw [←indicator_mgf hp E t]
    exact sum_nonneg fun x _ => mul_nonneg (hp.nn x) (exp_pos _).le
  rw [mgf_eq hp,exp_nat_mul]
  exact pow_le_pow_left₀ he (by rw [add_comm]; exact add_one_le_exp _) _

theorem markov (hp : Law p) (E : A → Prop) (F : (V → A) → Prop) (t b : ℝ)
    (hb : ∀ w, F w → b ≤ t*(count E w:ℝ)) :
    mass (iid118 p) F ≤ exp (Fintype.card V * (mass p E * (exp t - 1)) - b) := by
  rw [exp_sub,le_div_iff₀ (exp_pos _),mass,sum_mul]
  apply le_trans _ (mgf (V:=V) hp E t)
  refine sum_le_sum fun w _ => ?_
  have hw := (iid_law (V:=V) hp).nn w
  split
  · rename_i hf
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (hb w hf)) hw
  rw [zero_mul]
  exact mul_nonneg hw (exp_pos _).le

theorem rare_indicator (hp : Law p) (E : A → Prop) {a t : ℝ}
    (he : mass p E ≤ a*exp (-t)) : mass p E * (exp t - 1) ≤ a := by
  calc
    _ ≤ mass p E * exp t :=
      mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (mass_nn hp E)
    _ ≤ (a*exp (-t)) * exp t := mul_le_mul_of_nonneg_right he (exp_pos t).le
    _ = a := by rw [mul_assoc,←exp_add,neg_add_cancel,exp_zero,mul_one]

theorem rare_mgf (hp : Law p) (E : A → Prop) {a t : ℝ}
    (he : mass p E ≤ a*exp (-t)) :
    (∑ w : V → A, iid118 p w * exp (t*(count E w:ℝ))) ≤
      exp (a*Fintype.card V) := by
  apply (mgf hp E t).trans
  rw [exp_le_exp,mul_comm a]
  exact mul_le_mul_of_nonneg_left (rare_indicator hp E he) (Nat.cast_nonneg _)

theorem rare_tail (hp : Law p) (E : A → Prop) {a t : ℝ} (ht : 0 ≤ t)
    (he : mass p E ≤ a*exp (-t)) :
    mass (iid118 p) (fun w : V → A => ⌈a*Fintype.card V⌉₊ ≤ count E w) ≤
      exp (-(a*Fintype.card V)*(t-1)) := by
  apply le_trans (markov hp E _ t (t*(a*Fintype.card V)) (fun w hw =>
    mul_le_mul_of_nonneg_left (Nat.ceil_le.mp hw) ht))
  rw [exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (rare_indicator hp E he)
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))]

end PaperB.Overlap107.JSTail
#print axioms PaperB.Overlap107.JSTail.count_sum
#print axioms PaperB.Overlap107.JSTail.indicator_mgf
#print axioms PaperB.Overlap107.JSTail.mgf_eq
#print axioms PaperB.Overlap107.JSTail.mgf
#print axioms PaperB.Overlap107.JSTail.markov
#print axioms PaperB.Overlap107.JSTail.rare_indicator
#print axioms PaperB.Overlap107.JSTail.rare_mgf
#print axioms PaperB.Overlap107.JSTail.rare_tail
