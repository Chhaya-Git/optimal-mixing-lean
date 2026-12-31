module
public import Inputs94
public import High94

@[expose] public section

noncomputable section
namespace PaperB.Redraw93
open Real Tables92

def choiceB := 4/hitRate
def a₀ (B : ℝ) := exp (-(margin B)-1)*fraction B/128
def c₃ (B : ℝ) := min (1/2) (releaseRate*a₀ B/4)

theorem choice : 1 < choiceB ∧ 4 ≤ hitRate*choiceB := by
  have ht := rate_pos
  rw [choiceB,mul_div_cancel₀ _ ht.1.ne']
  exact ⟨(lt_div_iff₀ ht.1).mpr (by linarith only [ht.2]),le_refl _⟩

theorem short_constant {B : ℝ} (hB : 1 < B) : 0 < c₃ B := by
  have hp : 0 < 1+2*B := by linarith
  unfold c₃ a₀ releaseRate fraction
  exact lt_min (by norm_num) (by positivity)

private theorem price {ℓ B : ℝ} (hB : 1 < B) (hp : 0 < ℓ)
    (hl : 10^10*(1+2*B) ≤ log ℓ) :
    160000 ≤ releaseRate*a₀ B*ℓ := by
  let b := 2*128*(20*(1+2*B))
  let k := 2*2055+margin B+1
  have hb : 0 < b := by unfold b; linarith
  have he : releaseRate*a₀ B*ℓ = exp (-k)*ℓ/b := by
    unfold releaseRate a₀ fraction
    rw [show -k = -2*2055 + (-(margin B)-1) by unfold k; ring,exp_add]
    rw [eq_div_iff hb.ne']
    unfold b
    have h₀ : 0 < 1+2*B := by linarith
    field_simp
  rw [he,le_div_iff₀ hb,←log_le_log_iff (by positivity) (by positivity),
    log_mul (exp_pos _).ne' hp.ne',log_exp]
  have ht := log_le_sub_one_of_pos (by positivity : 0 < 160000*b)
  unfold k margin
  unfold b at ht
  linarith only [hl,hB,ht]

theorem window {ℓ B : ℝ} (hB : 1 < B) (hp : 0 < ℓ)
    (hl : 10^10*(1+2*B) ≤ log ℓ) :
    100 ≤ ℓ ∧ 40000 ≤ a₀ B*ℓ^2 ∧ 160000 ≤ releaseRate*a₀ B*ℓ ∧
      c₃ B*ℓ ≤ ℓ ∧ c₃ B*ℓ ≤ releaseRate*a₀ B/4*ℓ := by
  have hs : 100 ≤ ℓ := by linarith only [hl,hB,log_le_sub_one_of_pos hp]
  have hv : 120000*ℓ ≤ a₀ B*ℓ^2 := (parameters hB hp hl).2.2.2.2.2
  refine ⟨hs,by linarith only [hv,hs],price hB hp hl,?_,?_⟩
  · exact mul_le_of_le_one_left hp.le ((min_le_left _ _).trans (by norm_num))
  · exact mul_le_mul_of_nonneg_right (min_le_right _ _) hp.le

end PaperB.Redraw93
#print axioms PaperB.Redraw93.choice
#print axioms PaperB.Redraw93.short_constant
#print axioms PaperB.Redraw93.window
