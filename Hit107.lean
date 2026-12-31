module
public import Near107
public import Retain107
public import CountLarge107

@[expose] public section

/-! A source with a large squared distance can pay for its entire
correction. This makes the truncation in the analytic input explicit. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

def hsrc (x : Fin q → Fin q → ℝ) (P : Cell q → (Fin d → Cell q) → ℝ) (a : Cell q) :=
  hell (freq (P a)) (ref x a)
def tilted (x : Fin q → Fin q → ℝ) (P : Cell q → (Fin d → Cell q) → ℝ) (a : Cell q) :=
  tilt (freq (P a)) (ref x a)
def gain (x : Fin q → Fin q → ℝ) (P : Cell q → (Fin d → Cell q) → ℝ) (a : Cell q) :=
  log (pairHit x P a / (Draw84.p d (q-1))^2)

theorem chance_le {A : Type*} [Fintype A] {t : A → ℝ} (ht : Law t)
    (E : (Fin d → A) → Prop) : chance E t ≤ 1 := by
  calc
    _ ≤ ∑ z : Fin d → A, ∏ i, t (z i) := by
      refine sum_le_sum fun z _ => ?_
      unfold wordWeight
      split
      · exact le_rfl
      · exact prod_nonneg fun _ _ => ht.nn _
    _ = ∏ _i : Fin d, ∑ a, t a := (Fintype.prod_sum (fun (_ : Fin d) => t)).symm
    _ = 1 := prod_eq_one fun _ _ => ht.total

theorem Profile.large (D : Profile x P) {a : Cell q} (ha : 0 < cell x a)
    {τ B : ℝ} (hb : 0 ≤ B) (hc : -2*log (Draw84.p d (q-1)) ≤ B*τ)
    (hh : τ ≤ hsrc x P a) : gain x P a ≤ B*hsrc x P a := by
  have ht := tilt_law (freq_law (D.law a ha) D.len) (D.positive_ref ha)
  have hp : pairHit x P a ≤ 1 := chance_le ht (valid a)
  unfold gain
  rw [log_div (D.hit_pos a ha).ne' (pow_ne_zero _ D.p_pos.ne'),log_pow]
  push_cast
  linarith only [log_nonpos (D.hit_pos a ha).le hp,hc,mul_le_mul_of_nonneg_left hh hb]

theorem star_le (H : Balanced x) : star x ≤ dev x := by
  unfold star
  linarith only [loss_nn H]

theorem star_nonneg (H : Balanced x) (hq : (200:ℝ) ≤ q)
    (hd : ∀ i ∈ J x, 99/100 ≤ R x i i) : 0 ≤ star x := by
  have hp := cell_exp H hq (le_refl (300:ℝ)) hd ∅ (by simp)
  rw [sum_empty] at hp
  exact nonneg_of_mul_nonneg_right hp (by positivity)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.chance_le
#print axioms PaperB.Overlap107.Profile.large
#print axioms PaperB.Overlap107.star_nonneg
