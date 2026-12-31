module
public import Budget111
public import Symm111

@[expose] public section

/-! A sufficient pointwise differential estimate for the only remaining
profile comparison. It is automatic at product tables. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {a : Cell q} {t : Cell q → ℝ}

theorem price111_nonneg (a : Cell q) (t : Cell q → ℝ) : 0 ≤ price111 a t := by
  have ht : 0 ≤ tol q := by unfold tol; positivity
  have hm : 0 ≤ Mzero a t := add_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
    (sum_nonneg fun _ _ => sq_nonneg _)
  have hv : 0 ≤ deltaSq t := sum_nonneg fun _ _ => sq_nonneg _
  unfold price111
  positivity

theorem product_budget111 (D : Profile x P) (ha : 0 < cell x a)
    (ht : tilted x P a = product111 (tilted x P a)) :
    DerivativeBudget111 d a (tilted x P a) := by
  have hΔ (b) : change111 (tilted x P a) b = 0 :=
    sub_eq_zero.mpr (congrFun ht b)
  refine ⟨∅,by simp,?_⟩
  intro u _
  have hm : marked111 (d:=d) (valid a) (tilted x P a) u = 0 := by
    simp [marked111,hΔ]
  simp only [logSlope111,hm,zero_div,zero_add,sum_empty,mul_zero]
  exact (D.initial111 ha).trans (price111_nonneg _ _)

def SlopeHypothesis (d q : ℕ) : Prop :=
  ∀ {x : Fin q → Fin q → ℝ} {P : Cell q → (Fin d → Cell q) → ℝ},
    Profile x P → Aligned x → ∀ a, 0 < cell x a → hsrc x P a < 1/√q →
      tilted x P a ≠ product111 (tilted x P a) → DerivativeBudget111 d a (tilted x P a)

theorem derivative_covers (h : SlopeHypothesis d q) : Covers d q := by
  apply covers111
  intro x P D hx a ha hh
  apply D.of_derivative111 ha
  by_cases ht : tilted x P a = product111 (tilted x P a)
  · exact product_budget111 D ha ht
  exact h D hx a ha hh ht

theorem Profile.rate111 (D : Profile x P) (hl : 10^36 ≤ log (d:ℝ))
    (hb : |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q) (h : SlopeHypothesis d q) :
    phi x P ≤ 2*Draw84.rate d q ∧ (phi x P = 2*Draw84.rate d q → Independent x P) :=
  D.rate109 hl hb hs (derivative_covers h)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.product_budget111
#print axioms PaperB.Overlap107.derivative_covers
#print axioms PaperB.Overlap107.Profile.rate111

