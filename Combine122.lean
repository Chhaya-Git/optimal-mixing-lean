module
public import Cube122

@[expose] public section

/-! Preserve the mass of the small Fourier cube, paying the signed
error against a separately summable nonnegative envelope. -/
noncomputable section
open scoped Classical Real
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000

theorem combine122 {B : Type} [Fintype B] [DecidableEq B] {K n m : ℕ} (hK : 0 < K)
    (hn : 0 < n) (hm : m = K*n) (F G : (B → Fin m) → ℝ)
    {ε L : ℝ} (he : 0 < ε) (hg : ∀ a, 0 ≤ G a)
    (hu : √(n:ℝ) ^ Fintype.card B * ((∑ a, G a) / (m:ℝ)^Fintype.card B) ≤ L)
    (hp : ∀ a, ‖fun i => arc119 (a i)‖ ≤ 2*Real.pi/((K:ℝ)*√(n:ℝ)) → 1/4 ≤ F a)
    (hl : ∀ a, -(ε*G a) ≤ F a) :
    1/(4*(K:ℝ)^Fintype.card B) - ε*L ≤
      √(n:ℝ) ^ Fintype.card B * ((∑ a, F a) / (m:ℝ)^Fintype.card B) := by
  obtain ⟨T,ht,hc⟩ := cube122 B hK hn hm
  have hs (a : B → Fin m) : (if a ∈ T then (1:ℝ)/4 else 0) ≤ F a + ε*G a := by
    by_cases h : a ∈ T
    · rw [ite_eq_left h]
      exact (hp a (hc a h)).trans (le_add_of_nonneg_right (mul_nonneg he.le (hg a)))
    rw [ite_eq_right h]
    linarith only [hl a]
  have ht' := sum_le_sum (s:=univ) fun a _ => hs a
  rw [sum_add_distrib,←mul_sum] at ht'
  rw [sub_le_iff_le_add]
  refine (cube_mass122 hK hn hm T ht).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ht'
    (by positivity)) (by positivity)) ?_
  rw [add_div,mul_add,mul_div_assoc,mul_left_comm _ ε]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hu he.le)

theorem return_re122 {V C : Type} [Fintype V] [Fintype C] {d m : ℕ}
    (hm : Fintype.card V*d < m) (N : C → Finset C) (μ : marked118 C d → ℝ) :
    returnMass119 V N μ =
      (∑ a : reps118 N → Fin m,
        (series118 N μ (fun i => root119 m (a i)) ^ Fintype.card V).re) /
        (m:ℝ)^Fintype.card (reps118 N) := by
  have he := congrArg Complex.re (return_eq119 hm N μ)
  rw [Complex.ofReal_re,←Complex.ofReal_natCast,←Complex.ofReal_pow,
    Complex.div_ofReal_re,Complex.re_sum] at he
  exact he

end PaperB.Overlap107
#print axioms PaperB.Overlap107.combine122
#print axioms PaperB.Overlap107.return_re122
