module
public import Sign118
public import Signed118
public import Difference118

@[expose] public section

/-! The characteristic polynomial of signed counts agrees with the product of letter phases. All integer powers have nonzero bases on the torus. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C : Type} [Fintype C] {d : ℕ} {N : C → Finset C}
  {E : C → (Fin d → C) → Prop} {μ : marked118 C d → ℝ}
  {t : reps118 N → ℂ}

def series118 (N : C → Finset C) (μ : marked118 C d → ℝ) (t : reps118 N → ℂ) :=
  ∑ p, (μ p:ℂ) * ∏ e, t e ^ increment118 N p e

theorem power_sum118 {A : Type} (s : Finset A) {z : ℂ} (hz : z ≠ 0) (x : A → ℤ) :
    z^(∑ i ∈ s, x i) = ∏ i ∈ s, z^(x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi,prod_insert hi,zpow_add₀ hz,ih]

theorem word_product118 (ht : ∀ e, ‖t e‖ = 1) (p : marked118 C d) :
    (∏ e, t e ^ increment118 N p e) = wordPhase118 (directed118 N t) p := by
  rw [wordPhase118]
  simp only [directed118]
  rw [prod_comm (s:=univ) (t:=univ) (f:=fun i e =>
    (if (p.1,p.2 i) = e.val then t e else 1) *
    (if (p.1,p.2 i) = e.val.swap then (t e)⁻¹ else 1))]
  refine prod_congr rfl fun e _ => ?_
  have hn : t e ≠ 0 := norm_ne_zero_iff.mp ((ht e).trans_ne one_ne_zero)
  rw [increment118,power_sum118 univ hn]
  refine prod_congr rfl fun i _ => ?_
  rw [zpow_sub₀ hn,div_eq_mul_inv]
  split_ifs <;> simp

theorem series_eq118 (μ : marked118 C d → ℝ) (ht : ∀ e, ‖t e‖ = 1) :
    series118 N μ t = char118 μ (directed118 N t) :=
  sum_congr rfl fun p _ => congrArg (fun x => (μ p:ℂ)*x) (word_product118 ht p)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.power_sum118
#print axioms PaperB.Overlap107.word_product118
#print axioms PaperB.Overlap107.series_eq118
