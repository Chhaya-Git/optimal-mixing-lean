module
public import Start100
public import Rung100
public import ChooseD50

@[expose] public section

noncomputable section
namespace PaperB.Redraw93
open Real

def loss100 : ℝ := 3+2/c₃ choiceB
def price100 : ℝ := exp (2*(2+(loss100+4)+10))

/-- A single constant price suffices for all rungs once it fits below log ℓ. -/
theorem choose100 {ℓ : ℝ} (hl : 10^36 ≤ ℓ) (hb : price100 ≤ log ℓ) :
    1 ≤ price100 ∧ log (32*price100) ≤ ℓ/100 ∧ 2 ≤ cutoff100 ℓ ∧
    (∀ x : ℝ, x ≤ ℓ → 3+x/((cutoff100 ℓ:ℝ)-1) ≤ loss100) ∧
    ∃ N, GridD50.params ℓ price100 (cutoff100 ℓ) N ∧ (ScalesD50.r N)^2 ≤ 4*ℓ := by
  have hℓ : 0 < ℓ := by linarith only [hl]
  have hc := short_constant choice.1
  have hprice : 2*(2+(3+2/c₃ choiceB+4)+10)+1 ≤ price100 :=
    add_one_le_exp _
  have hpos : 0 ≤ 2/c₃ choiceB := by positivity
  have h₁ : 1 ≤ price100 := by linarith only [hprice,hpos]
  have hp := zero_lt_one.trans_le h₁
  have h₂ : 2/c₃ choiceB ≤ price100 := by linarith only [hprice,hpos]
  have hlog : log (32*price100) ≤ ℓ/100 := by
    have hu := log_le_sub_one_of_pos (show 0 < ℓ/10000 by positivity)
    rw [log_div hℓ.ne' (by norm_num)] at hu
    linarith only [log_le_sub_one_of_pos (show 0 < 32*price100 by positivity),
      hu,hl,hb,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10000)]
  have hcut : c₃ choiceB*ℓ ≤ (cutoff100 ℓ:ℝ) := Nat.le_ceil _
  have hbig : 2 ≤ (cutoff100 ℓ:ℝ) := by
    apply le_trans _ hcut
    rw [mul_comm,← div_le_iff₀ hc]
    exact h₂.trans (hb.trans (by linarith only [log_le_sub_one_of_pos hℓ]))
  refine ⟨h₁,hlog,by exact_mod_cast hbig,?_,ChooseD50.choose hl h₁ hb ?_⟩
  · intro x hx
    unfold loss100
    apply add_le_add_right
    rw [div_le_div_iff₀ (by linarith only [hbig]) hc]
    linarith only [mul_le_mul_of_nonneg_left hx hc.le,hbig,hcut]
  · rw [← mul_div_assoc,le_div_iff₀ hℓ]
    have hprod := (div_le_iff₀ hc).mp h₂
    linarith only [mul_le_mul_of_nonneg_right hcut hp.le,
      mul_le_mul_of_nonneg_right hprod hℓ.le,hℓ]

end PaperB.Redraw93
#print axioms PaperB.Redraw93.choose100
