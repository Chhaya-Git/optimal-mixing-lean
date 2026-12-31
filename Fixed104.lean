module
public import Program100
public import Density103
public import RegimeF50
public import RegularK50

@[expose] public section

/-! The original first-stage exposure works with the same threshold
as the transition argument. Calibrate its auxiliary loss so that the
rounded grid level agrees exactly with the redraw's cutoff. -/
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Real RangeF50 ConstantsK50 InputsK50
set_option maxHeartbeats 1500000
variable {n q d m : ℕ} {ℓ : ℝ}

def loss104 : ℝ := log (8000/c₃ choiceB)/400-100
def price104 : ℝ := B (1/400) loss104

theorem loss104_le : 2000 ≤ loss104 := by
  have hc := short_constant choice.1
  have hf : Tables92.fraction choiceB ≤ 1 := by
    unfold Tables92.fraction
    exact div_le_self (by norm_num) (by linarith only [choice.1])
  have hr : releaseRate ≤ 1 := by
    unfold releaseRate
    exact (div_le_self (exp_pos _).le (by norm_num)).trans (Real.exp_le_one_iff.mpr (by norm_num))
  have h₁ : a₀ choiceB ≤ exp (-840000) := by
    unfold a₀
    have he : exp (-Tables92.margin choiceB-1) ≤ exp (-840000) := by
      rw [exp_le_exp, Tables92.margin]
      linarith only [choice.1]
    linarith only [he, mul_le_mul_of_nonneg_left hf (exp_pos (-Tables92.margin choiceB-1)).le,
      exp_pos (-840000)]
  have hp : 0 < a₀ choiceB := by
    have hh : 0 < 1+2*choiceB := by linarith only [choice.1]
    unfold a₀ Tables92.fraction
    positivity
  have h₂ : c₃ choiceB ≤ exp (-840000) := by
    linarith only [show c₃ choiceB ≤ releaseRate*a₀ choiceB/4 from min_le_right _ _,
      mul_le_mul_of_nonneg_right hr hp.le,h₁,hp]
  have h₃ : 840000 ≤ log (8000/c₃ choiceB) := by
    rw [le_log_iff_exp_le (by positivity),le_div_iff₀ hc]
    have h₄ := mul_le_mul_of_nonneg_left h₂ (exp_pos 840000).le
    rw [← exp_add,add_neg_cancel,exp_zero] at h₄
    linarith only [h₄]
  unfold loss104
  linarith only [h₃]

theorem level104 (ℓ : ℝ) : level (1/400) loss104 ℓ = cutoff100 ℓ := by
  have hc := short_constant choice.1
  have he : first (1/400) loss104 = log (8000/c₃ choiceB) := by
    unfold first loss104
    ring
  rw [level,L,he,exp_log (by positivity),cutoff100]
  congr 1
  field_simp

theorem off104 (H : RangeF50.Range n d q ℓ) (hlo : ℓ/2 ≤ (d:ℝ)/q)
    (hb : price104 ≤ log ℓ) (hm : (m:ℝ) ≤ n/(2*(d:ℝ)*ℓ^10)) :
    Off n q m (threshold ℓ) (99/100) ℓ (1/400) loss104 := by
  have hl := H.data.hℓ
  have hd := H.data.hd
  have hp : (m:ℝ) ≤ (n:ℝ)*Density103.fraction d ℓ := by
    rw [Density103.fraction,← mul_div_assoc,mul_one]
    refine hm.trans (div_le_div_of_nonneg_left H.data.hn.le (by positivity) ?_)
    linarith only [show 0 ≤ (d:ℝ)*ℓ^10 by positivity]
  have hpin : ℓ*((m:ℝ)+1) ≤ n := by
    exact le_trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hl.le (by linarith only [exp_pos ℓ] : 1 ≤ 1+exp ℓ))
      (by positivity)) (Density103.pins H.data hp)
  have ht : Frame45.ratio q ℓ = (d:ℝ)/q := by rw [Frame45.ratio,H.data.log]
  have hh : (threshold ℓ:ℝ) ≤ ℓ/1000 := Nat.floor_le (by positivity)
  have hf : ℓ/1000 < (threshold ℓ:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨H.data.min,H.colors,?_,ht.symm ▸ hlo,H.data.log.symm ▸ H.size,hpin,
    by norm_num,by norm_num,by norm_num,by linarith only [loss104_le],?_,?_,hb⟩
  · rw [ht]
    exact H.off.trans (by unfold limit; linarith)
  · rw [ht]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right loss104_le
      (by linarith only [hf,H.data.min]))
    linarith only [H.ratio,H.data.min,hf]
  exact_mod_cast (show (threshold ℓ:ℝ) ≤ q by linarith only [hh,H.large,H.data.min])

theorem rule104 (H : RangeF50.Range n d q ℓ) (hlo : ℓ/2 ≤ (d:ℝ)/q)
    (hb : price104 ≤ log ℓ) (hm : (m:ℝ) ≤ n/(2*(d:ℝ)*ℓ^10)) :
    ScheduleR50.rule n q (threshold ℓ) d (99/100*n+m+1) (1/500) (2*cutoff100 ℓ+5) := by
  have h := FixedK50.fixed (off104 H hlo hb hm)
  rwa [level104,H.data.log] at h

end PaperB.Redraw93
#print axioms PaperB.Redraw93.loss104_le
#print axioms PaperB.Redraw93.level104
#print axioms PaperB.Redraw93.off104
#print axioms PaperB.Redraw93.rule104
