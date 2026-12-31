module
public import Delta107

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1800000
variable {q : ℕ} {t w v : Cell q → ℝ} {x : Fin q → Fin q → ℝ} {a : Cell q}

theorem tilt_distance (ht : Law t) (hw : Law w) (hq : 1 ≤ (q:ℝ))
    (hc : ∀ j, lineCol w j ≤ 2/(q:ℝ)) (hh : hell t w ≤ 2/√q) :
    (q:ℝ)*(∑ j, (lineCol t j)^2) ≤ 64 ∧ distSq t w ≤ (20/√q)*hell t w := by
  let f (b : Cell q) := (√(t b)-√(w b))^2
  let e (j : Fin q) := ∑ i, f (i,j)
  have hp : 0 < (q:ℝ) := by linarith
  have hs : 0 < √(q:ℝ) := by positivity
  have hn (j) : 0 ≤ e j := sum_nonneg fun _ _ => sq_nonneg _
  have he : ∑ j, e j = hell t w := by
    unfold hell e
    rw [Fintype.sum_prod_type,sum_comm]
  have h0 (b) : t b ≤ 2*w b+2*f b := by
    unfold f
    linarith only [sq_sqrt (ht.nn b),sq_sqrt (hw.nn b),sq_nonneg (√(t b)-2*√(w b))]
  constructor
  · have h₂ (j) : (lineCol t j)^2 ≤ 8*(2/(q:ℝ))^2+8*hell t w*e j := by
      have h := sum_le_sum (s:=univ) fun i _ => h0 (i,j)
      rw [sum_add_distrib,←mul_sum,←mul_sum] at h
      change lineCol t j ≤ 2*lineCol w j + 2*e j at h
      have h' : lineCol t j ≤ 2*(2/(q:ℝ))+2*e j := by linarith only [h,hc j]
      have hu : e j ≤ hell t w :=
        (single_le_sum (f:=e) (fun i _ => hn i) (mem_univ j)).trans_eq he
      linarith only [pow_le_pow_left₀ (show 0 ≤ lineCol t j from sum_nonneg fun _ _ => ht.nn _) h' 2,
        sq_nonneg (2/(q:ℝ)-e j),mul_le_mul_of_nonneg_right hu (hn j)]
    have h₃ := sum_le_sum (s:=univ) fun j _ => h₂ j
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,←mul_sum,he] at h₃
    have h₄ := pow_le_pow_left₀ (hell_nonneg t w) hh 2
    rw [div_pow,sq_sqrt hp.le] at h₄
    refine (mul_le_mul_of_nonneg_left h₃ hp.le).trans ?_
    rw [show 8*hell t w*hell t w = 8*(hell t w)^2 by ring]
    refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left h₄ (by norm_num : (0:ℝ) ≤ 8))) hp.le).trans ?_
    field_simp
    linarith
  · unfold distSq
    change _ ≤ _ * ∑ b, f b
    rw [mul_sum]
    refine sum_le_sum fun b _ => ?_
    have hb : w b ≤ 2/√q := by
      have hu : w b ≤ lineCol w b.2 :=
        single_le_sum (f:=fun i => w (i,b.2)) (fun i _ => hw.nn _) (mem_univ b.1)
      exact (hu.trans (hc b.2)).trans (div_le_div_of_nonneg_left (by norm_num) hs
        (sqrt_le_iff.mpr ⟨hp.le,le_self_pow₀ hq (by decide)⟩))
    have hf : f b ≤ 2/√q :=
      (single_le_sum (f:=f) (fun _ _ => sq_nonneg _) (mem_univ b)).trans hh
    have hh' : (√(t b)+√(w b))^2 ≤ 20/√q := by
      have h20 : 20/√q = 10*(2/√q) := by ring
      linarith only [h20,h0 b,hb,hf,sq_sqrt (ht.nn b),sq_sqrt (hw.nn b),
        sq_nonneg (√(t b)-√(w b)),show 0 ≤ 2/√q by positivity]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hh' (show 0 ≤ f b from sq_nonneg _))
    unfold f
    rw [←mul_pow,←sq_sub_sq,sq_sqrt (ht.nn b),sq_sqrt (hw.nn b)]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.tilt_distance
