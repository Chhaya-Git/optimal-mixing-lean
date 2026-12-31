module
public import Flat108

@[expose] public section

/-! Tightness at the independent overlap forces equality in the
word entropy bound separately at every source. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}


variable (D : Profile x P)
include D

theorem Profile.tight_sum (hz : dev x = 0) (hc : 2*Draw84.rate d q ≤ phi x P)
    (hi : 0 ≤ info x) (ht : correction x P ≤ 0) :
    (∑ a, cell x a * log (pairHit x P a)) - (d:ℝ)/2 * crossLog x P - (d:ℝ)/2 * hbar x P ≤
      (∑ a, cell x a * entropy (P a)) - (d:ℝ)/2 * (∑ a, cell x a * entropy (freq (P a))) := by
  rw [phi,D.chain,Draw84.rate] at hc
  rw [D.correction_eq] at ht
  have h := D.cross_bound
  rw [hz,zero_div,add_zero,log_one] at h
  linarith only [hc,hi,ht,information x,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) d),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) D.hbar_nonneg]

theorem Profile.tight_word (hz : dev x = 0) (hc : 2*Draw84.rate d q ≤ phi x P)
    (hi : 0 ≤ info x) (ht : correction x P ≤ 0) (a : Cell q) :
    entropy (P a) + d * (∑ b, freq (P a) b * log (tilted x P a b)) =
    log (chance (d:=d) (valid a) (tilted x P a)) := by
  have hp (b : Cell q) : 0 < cell x b := by
    rw [cell,dev_zero108 D.bal hz]
    have hq : 0 < (q:ℝ) := by linarith only [size D.bal]
    positivity
  have hv := freq_law (D.law a (hp a)) D.len
  have hs := D.positive_ref (hp a)
  have he := (word_entropy D.len (D.law a (hp a)) (D.support a (hp a))
    (tilt_law hv hs) (tilt_pos hv hs)).2
  refine le_antisymm he ?_
  by_contra! hn
  have htight := D.tight_sum hz hc hi ht
  unfold crossLog hbar at htight
  rw [mul_sum _ _ (d/2:ℝ),mul_sum _ _ (d/2:ℝ),mul_sum _ _ (d/2:ℝ)] at htight
  simp only [←sum_sub_distrib] at htight
  refine (not_lt_of_ge htight) (sum_lt_sum ?_ ⟨a,mem_univ a,?_⟩)
  · intro b _
    have h := (split_word D.len (D.law b (hp b)) (D.support b (hp b))
      (ref_law D.bal b) (D.positive_ref (hp b))).2
    unfold pairHit
    linarith only [mul_le_mul_of_nonneg_left h (hp b).le]
  · unfold tilted at hn
    unfold pairHit
    have h := tilt_log hv (ref_law D.bal a) hs
    have hd := Nat.cast_nonneg (α:=ℝ) d
    linarith only [mul_lt_mul_of_pos_left hn (hp a),
      mul_le_mul_of_nonneg_left h (mul_nonneg hd (hp a).le)]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Profile.tight_word

