module
public import Zero108

@[expose] public section

/-! Equality in the entropy estimate fixes the entire law on words.
Apply Gibbs to the normalized geometric mean to bound the squared
Hellinger distance by the entropy deficit. -/
noncomputable section
namespace PaperB.Overlap107
open Finset
open Real (log log_prod log_one log_div)
set_option maxHeartbeats 1500000

theorem gibbs_equality108 {A : Type*} [Fintype A] {p w : A → ℝ}
    (hp : Law p) (hw : Law w) (hs : ∀ a, 0 < p a → 0 < w a)
    (he : entropy p + ∑ a, p a * log (w a) = 0) : p = w := by
  have ht := tilt_law hp hs
  have hg := gibbs hp ht.nn (tilt_pos hp hs)
  rw [ht.total,log_one] at hg
  exact hell_zero108 hp hw (by linarith only [hg,he,tilt_log hp hw hs,hell_nonneg p w])

theorem word_equality {A : Type*} [Fintype A] {d : ℕ} {π : (Fin d → A) → ℝ}
    {E : (Fin d → A) → Prop} {t : A → ℝ} (hd : 0 < d) (hp : Law π)
    (he : ∀ z, 0 < π z → E z) (ht : Law t) (hs : ∀ a, 0 < freq π a → 0 < t a)
    (h : entropy π + d * (∑ a, freq π a * log (t a)) = log (chance E t)) :
    ∀ z, π z = wordWeight E t z / chance E t := by
  let w (z : Fin d → A) := wordWeight E t z / chance E t
  have hc := (word_entropy hd hp he ht hs).1
  have hw : Law w := by
    constructor
    · intro z
      refine div_nonneg ?_ hc.le
      unfold wordWeight
      split
      · exact prod_nonneg fun i _ => ht.nn _
      · exact le_rfl
    · unfold w
      rw [←sum_div]
      exact div_self hc.ne'
  have hz (z : Fin d → A) (hu : 0 < π z) (i : Fin d) : 0 < t (z i) :=
    hs _ (freq_support hp hd z hu i)
  have hr (z : Fin d → A) (hu : 0 < π z) : 0 < wordWeight E t z := by
    rw [wordWeight,ite_eq_left (he z hu)]
    exact prod_pos fun i _ => hz z hu i
  have hl (z : Fin d → A) : π z * log (w z) =
      π z * (∑ i, log (t (z i))) - π z * log (chance E t) := by
    rcases (hp.nn z).eq_or_lt with hu|hu
    · rw [←hu,zero_mul,zero_mul,zero_mul,sub_zero]
    unfold w
    rw [log_div (hr z hu).ne' hc.ne',wordWeight,ite_eq_left (he z hu),
      log_prod (fun i _ => (hz z hu i).ne'),mul_sub]
  have hsum : entropy π + ∑ z, π z * log (w z) = 0 := by
    simp_rw [hl]
    rw [sum_sub_distrib,←sum_mul,hp.total,one_mul,
      freq_average (π:=π) hd (fun a => log (t a))]
    linarith only [h]
  exact congrFun (gibbs_equality108 hp hw (fun z hu => div_pos (hr z hu) hc) hsum)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.gibbs_equality108
#print axioms PaperB.Overlap107.word_equality
