module
public import Coercive119
public import Angle119

@[expose] public section

/-! Gaussian damping near one, uniform over laws retaining half the mass of every reference word. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C : Type} [Fintype C] {d : ℕ} {N : C → Finset C}
  {μ ν : marked118 C d → ℝ} {E : C → (Fin d → C) → Prop}
  {t : reps118 N → ℂ}

def damped119 (N : C → Finset C) (μ : marked118 C d → ℝ) :=
  ∃ c r : ℝ, 0 < c ∧ 0 < r ∧ ∀ ν : marked118 C d → ℝ,
    Law ν → (∀ p, μ p ≤ 2*ν p) →
    ∀ u : reps118 N → ℝ, ‖u‖ ≤ r →
      ‖series118 N ν (fun e => Complex.exp (u e * Complex.I))‖ ≤ exp (-c*‖u‖^2)

theorem near119 (hs : ∀ a b, b ∈ N a ↔ a ∈ N b)
    (hc : ∀ a b, ∃ c, c ∈ N a ∧ c ∈ N b) (hsp : spare118 d N E)
    (hm : Law μ) (hp : ∀ a z, E a z → 0 < μ (a,z)) : damped119 N μ := by
  obtain ⟨c,hc',h₁⟩ := spread119 hs hc hsp hm hp
  obtain ⟨r,hr,h₂⟩ := angle_small119 N d
  refine ⟨c/40,r,by positivity,hr,?_⟩
  intro ν hn hv u hu
  rw [angle_eq119]
  refine (damping119 hn (angle119 u) (fun p _ => h₂ u hu p)).trans
    (exp_le_exp.mpr ?_)
  have h₃ : c * ‖u‖^2 ≤
      4 * ∑ a, ∑ b, ν a * ν b * (angle119 u a - angle119 u b)^2 := by
    refine (h₁ u).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun a _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun b _ => ?_
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact (mul_le_mul (hv a) (hv b) (hm.nn b)
      (mul_nonneg (by norm_num) (hn.nn a))).trans_eq (by ring)
  linarith only [h₃]

theorem one_damped119 {q : ℕ} (hq : 3 ≤ q) (hd : q ≤ d) :
    damped119 oneN117 (oneμ118 d q) := by
  have H := one_exp118 hq (by omega : q-1 ≤ d)
  exact near119 one_sym117 (third_one118 hq) (one_spare118 hq hd) H.law H.positive

theorem two_damped119 {q : ℕ} (hq : 3 ≤ q) (hd : q ≤ d) :
    damped119 twoN117 (twoμ118 d q) := by
  have H := two_exp118 hq (by omega : q-1 ≤ d)
  exact near119 two_sym117 (third_two118 hq) (two_spare118 hq hd) H.law H.positive

end PaperB.Overlap107
#print axioms PaperB.Overlap107.near119
#print axioms PaperB.Overlap107.one_damped119
#print axioms PaperB.Overlap107.two_damped119
