module
public import TruncateK50

@[expose] public section

/-! All grid levels meet the numerical conditions together. -/
noncomputable section
open scoped Classical
open Finset Real PaperB ScalesD50
namespace GridK50
set_option maxHeartbeats 1700000
variable {n q m M k₀ k N j : ℕ} {ℓ p₀ s c d x t z u A R H : ℝ}

open ConstantsK50 InputsK50
open Frame45 (ratio)
variable (D : Off n q M k₀ p₀ ℓ s c)
include D

lemma volume :
    (n:ℝ)/200+M+1 ≤ (1/16)*(1-1/2)*(1-exp ℓ/n)*n := by
  have he : 1/ℓ ≤ 1/1000 := one_div_le_one_div_of_le (by norm_num) (by linarith [D.min])
  have h₁ := mul_le_mul_of_nonneg_right he D.hn.le
  have h₂ := mul_le_mul_of_nonneg_right ((DensityK50.density D).trans he) D.hn.le
  linarith only [DensityK50.pins D,D.hn,h₁,h₂]

lemma loss (hj : r j ≤ ℓ) : 2*TruncateK50.trunc s c j ≤ (1/2)*ratio q ℓ := by
  have ht := (base_le s c).trans D.large
  have hl := Real.log_le_log (by linarith [one j] : 0 < r j) hj
  unfold TruncateK50.trunc
  linarith only [ht,hl,D.log,D.log_small,D.lower]

lemma grid (g : GridD50.params ℓ (B s c) (level s c ℓ) N) (hj : j ≤ N) :
    ScheduleR50.rule n q (level s c ℓ) (exp ℓ) ((n:ℝ)/200+M+1) (1/(r j)^10)
      (2/price (B s c/ℓ) j+5) := by
  have hx := g.schedule.narrow hj
  have hr : 0 < r j := by linarith [one j]
  have hp : 0 < price (B s c/ℓ) j := mul_pos hr g.schedule.pos
  have hu : price (B s c/ℓ) j < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mono hj) g.schedule.pos.le) g.schedule.short
  refine RuleK50.rule D (ThresholdK50.two D) (ThresholdK50.limit D)
    (by linarith [Lpos s c]) (y:=1/2) (by norm_num) (by norm_num)
    (t:=1/16) (by norm_num) (by norm_num) (TruncateK50.pos s c j)
    (loss D hx) (volume D) ?_ (by positivity) (TruncateK50.target D hu) (TruncateK50.margin D j)
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hr.le hx 10)

theorem choose :
    ∃ N, GridD50.params ℓ (B s c) (level s c ℓ) N ∧ (r N)^2 ≤ 4*ℓ ∧
      ScheduleR50.Schedule n q M k₀ (level s c ℓ) N (exp ℓ) p₀ ℓ (B s c) := by
  obtain ⟨N,g,h⟩ := ThresholdK50.choose D
  exact ⟨N,g,h,by linarith [D.d_large],D.order,by linarith [D.margin,D.pos],
    ThresholdK50.order D,ThresholdK50.floor D,D.palette,FixedK50.fixed D,
    fun _ hj => grid D g hj⟩

end GridK50
#print axioms GridK50.choose
