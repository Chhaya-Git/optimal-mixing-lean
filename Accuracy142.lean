module
public import Common139

@[expose] public section

/-! Relative accuracy for every transition probability bounds the quadratic
form of the same iterate on all mean-zero functions. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset Flags Flags.Secant Results110
set_option maxHeartbeats 1700000
variable {V : Type} [Fintype V] {G : Network V} {q : ℕ}

theorem expansion142 (f : G.State (Fin q) → ℝ) (s : G.State (Fin q)) (k : ℕ) :
    G.heat^[k] f s = ∑ t, G.heat^[k] (atom139 t) s * f t := by
  induction k generalizing s with
  | zero =>
    simp [atom139]
  | succ k ih =>
    simp only [Function.iterate_succ_apply',Network.heat,Network.draw,ih,
      div_mul_eq_mul_div,sum_mul]
    rw [←sum_div,sum_comm (s:=univ (α:=G.State (Fin q)))]
    simp_rw [←sum_div]
    exact congrArg (fun z : ℝ => z / (Fintype.card V:ℝ)) (sum_congr rfl
      fun i _ => congrArg (fun z : ℝ => z / ((G.legal i s).card:ℝ)) sum_comm)

theorem centered142 {η : ℝ} {k : ℕ} (h : accuracy G q η k)
    (f : G.State (Fin q) → ℝ) (hf : tot G.uniform f = 0) (s : G.State (Fin q)) :
    |G.heat^[k] f s| ≤ η * ∑ t, G.uniform t * |f t| := by
  unfold tot at hf
  rw [expansion142,←sub_zero (∑ t, G.heat^[k] (atom139 t) s * f t),←hf,←sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => ?_)
  rw [←sub_mul,abs_mul,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have hp := G.uniform_pos t
  have hh := mul_le_mul_of_nonneg_right (h s t) hp.le
  have heq (z : ℝ) : |z / G.uniform t - 1| * G.uniform t = |z-G.uniform t| := by
    conv_lhs => rhs; rw [←abs_of_pos hp]
    rw [←abs_mul,sub_mul,div_mul_cancel₀ _ hp.ne',one_mul]
  rw [heq] at hh
  exact hh

theorem abs_mass142 (f : G.State (Fin q) → ℝ) :
    (∑ t, G.uniform t * |f t|)^2 ≤ mass G.uniform f := by
  cases isEmpty_or_nonempty (G.State (Fin q)) with
  | inl => simp [mass,tot]
  | inr =>
    let b := ∑ t, G.uniform t * |f t|
    have hx : (∑ t, G.uniform t * |f t|) = b := rfl
    have hb : 0 ≤ ∑ t, G.uniform t * (|f t| - b)^2 :=
      sum_nonneg fun t _ => mul_nonneg (G.uniform_pos t).le (sq_nonneg _)
    simp only [sub_sq,sq_abs,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,
      show ∀ t, G.uniform t * (2 * |f t| * b) = (G.uniform t * |f t|) * (2*b) from
        fun _ => by ring,←sum_mul,G.uniform_sum,hx] at hb
    rw [hx,mass,tot]
    linarith only [hb]

theorem accuracy142 {η : ℝ} {k : ℕ} (he : 0 < η) (h : accuracy G q η k)
    (f : G.State (Fin q) → ℝ) (hf : tot G.uniform f = 0) :
    pair G.uniform (G.heat^[k] f) f ≤ η * mass G.uniform f := by
  let b := ∑ t, G.uniform t * |f t|
  calc
    _ ≤ ∑ t, (η*b) * (G.uniform t * |f t|) := by
      apply sum_le_sum
      intro t _
      rw [mul_left_comm (η*b)]
      apply mul_le_mul_of_nonneg_left _ (G.uniform_pos t).le
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (centered142 h f hf t) (abs_nonneg _)
    _ = η*b^2 := by rw [←mul_sum,sq,←mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (abs_mass142 f) he.le

end PaperB.Overlap107
#print axioms PaperB.Overlap107.expansion142
#print axioms PaperB.Overlap107.centered142
#print axioms PaperB.Overlap107.abs_mass142
#print axioms PaperB.Overlap107.accuracy142
