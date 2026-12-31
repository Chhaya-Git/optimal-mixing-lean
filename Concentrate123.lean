module
public import TiltProduct120

@[expose] public section

/-! Exponential concentration of a fixed mean-zero statistic under the iid law.
No positive lower bound on atom masses or on the variance is needed. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000

variable {A : Type} [Fintype A] {μ : A → ℝ} {X : A → ℝ} {L : ℝ}

theorem small_tilt123 (hm : Law μ) (hz : (∑ a, μ a * X a) = 0) (hL : 0 < L) :
    ∃ t : ℝ, 0 < t ∧ log (partition119 μ (fun a => t * X a)) ≤ t*L/2 := by
  let B := ∑ a, |X a|
  let E := ∑ a, μ a * (X a)^2
  have hB : 0 ≤ B := sum_nonneg fun _ _ => abs_nonneg _
  have hE : 0 ≤ E := sum_nonneg fun a _ => mul_nonneg (hm.nn _) (sq_nonneg _)
  let t := min ((1/2/4)/(B+1)) ((L/2)/(E+1))
  have ht : 0 < t := by unfold t; positivity
  have htB : t * (B+1) ≤ 1/2/4 :=
    (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have htE : t * (E+1) ≤ L/2 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hu (a : A) (_ : 0 < μ a) : |t * X a| ≤ 1/2/4 := by
    rw [abs_mul, abs_of_pos ht]
    have ha : |X a| ≤ B := single_le_sum (f:=fun b => |X b|)
      (fun _ _ => abs_nonneg _) (mem_univ a)
    exact (mul_le_mul_of_nonneg_left (ha.trans (le_add_of_nonneg_right zero_le_one))
      ht.le).trans htB
  have hzero : ∑ a, μ a * (t * X a) = 0 := by
    simp_rw [mul_left_comm (μ _) t]
    rw [←mul_sum,hz,mul_zero]
  refine ⟨t,ht,(log_partition120 hm _ hzero (by norm_num) le_rfl hu).trans ?_⟩
  have he : (∑ a, μ a * (t * X a)^2) = t^2 * E := by
    simp_rw [mul_pow,mul_left_comm (μ _) (t^2)]
    exact (mul_sum _ _ _).symm
  rw [he]
  have hx : t*E ≤ L/2 := by linarith only [htE,ht]
  linarith only [mul_le_mul_of_nonneg_left hx ht.le,mul_pos ht hL]

theorem chernoff123 (hm : Law μ) (hz : (∑ a, μ a * X a) = 0) (hL : 0 < L) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ (V : Type) [Fintype V],
      (∑ f : V → A, if (Fintype.card V:ℝ)*L ≤ ∑ v, X (f v)
        then iid118 μ f else 0) ≤ ρ^Fintype.card V := by
  obtain ⟨t,ht,hp⟩ := small_tilt123 hm hz hL
  let T := fun a => t * X a
  refine ⟨exp (-(t*L/2)), exp_pos _, exp_lt_one_iff.mpr (by
    exact neg_neg_of_pos (by positivity)), ?_⟩
  intro V _
  have hw := iid_law118 (V:=V) (tilted119 hm T).1
  rw [←exp_nat_mul]
  calc
    _ ≤ ∑ f : V → A, iid118 (tilt119 μ T) f * exp ((Fintype.card V:ℝ)*(-(t*L/2))) := by
      refine sum_le_sum fun f _ => ?_
      split
      · rename_i hf
        rw [iid_tilt120 hm T f]
        refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (hw.nn f)
        change (Fintype.card V:ℝ)*log (partition119 μ (fun a => t * X a)) -
          ∑ v, t*X (f v) ≤ _
        rw [←mul_sum]
        linarith only [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (Fintype.card V)),
          mul_le_mul_of_nonneg_left hf ht.le]
      exact mul_nonneg (hw.nn f) (exp_pos _).le
    _ = _ := by rw [←sum_mul,hw.total,one_mul]

theorem concentrate123 (hm : Law μ) (hz : (∑ a, μ a * X a) = 0) (hL : 0 < L) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ (V : Type) [Fintype V] [Nonempty V],
      (∑ f : V → A, if (Fintype.card V:ℝ)*L ≤ |∑ v, X (f v)|
        then iid118 μ f else 0) ≤ 2*ρ^Fintype.card V := by
  obtain ⟨p,hp,hp',h₁⟩ := chernoff123 hm hz hL
  have hn : (∑ a, μ a * (-X a)) = 0 := by simp only [mul_neg,sum_neg_distrib,hz,neg_zero]
  obtain ⟨q,hq,hq',h₂⟩ := chernoff123 (X:=fun a => -X a) hm hn hL
  refine ⟨max p q,hp.trans_le (le_max_left _ _),max_lt hp' hq',?_⟩
  intro V _ _
  have hs := add_le_add (h₁ V) (h₂ V)
  rw [←sum_add_distrib] at hs
  rw [two_mul]
  refine le_trans ?_ (hs.trans (add_le_add
    (pow_le_pow_left₀ hp.le (le_max_left _ _) _) (pow_le_pow_left₀ hq.le (le_max_right _ _) _)))
  refine sum_le_sum fun f _ => ?_
  have h₀ := (iid_law118 hm).nn f
  rw [sum_neg_distrib]
  rcases le_total 0 (∑ v, X (f v)) with h | h
  · rw [abs_of_nonneg h]
    exact le_add_of_nonneg_right (ite_nonneg h₀ le_rfl)
  rw [abs_of_nonpos h]
  exact le_add_of_nonneg_left (ite_nonneg h₀ le_rfl)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.small_tilt123
#print axioms PaperB.Overlap107.chernoff123
#print axioms PaperB.Overlap107.concentrate123
