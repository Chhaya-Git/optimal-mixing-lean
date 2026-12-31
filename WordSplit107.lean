module
public import Tilt107
public import WordMean107

@[expose] public section

/-! Entropy splitting on words. No lower bound on off-support
probabilities is assumed. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
open Real (log log_prod)
set_option maxHeartbeats 1500000
variable {A : Type*} [Fintype A] {d : ℕ}

def wordWeight (E : (Fin d → A) → Prop) (t : A → ℝ) (z : Fin d → A) :=
  if E z then ∏ i, t (z i) else 0

def chance (E : (Fin d → A) → Prop) (t : A → ℝ) :=
  ∑ z, wordWeight E t z

variable {π : (Fin d → A) → ℝ} {w : A → ℝ} {E : (Fin d → A) → Prop}

theorem word_entropy (hd : 0 < d) (hp : Law π) (he : ∀ z, 0 < π z → E z)
    {t : A → ℝ} (ht : Law t) (hs : ∀ a, 0 < freq π a → 0 < t a) :
    0 < chance E t ∧
    entropy π + d * (∑ a, freq π a * log (t a)) ≤ log (chance E t) := by
  have hn (z : Fin d → A) : 0 ≤ wordWeight E t z := by
    unfold wordWeight
    split
    · exact prod_nonneg fun _ _ => ht.nn _
    · exact le_rfl
  have hz (z : Fin d → A) (h : 0 < π z) (i : Fin d) : 0 < t (z i) :=
    hs _ (freq_support hp hd z h i)
  have hr (z : Fin d → A) (h : 0 < π z) : 0 < wordWeight E t z := by
    rw [wordWeight, ite_eq_left (he z h)]
    exact prod_pos fun i _ => hz z h i
  refine ⟨positive_sum hp hn hr, ?_⟩
  have hl (z : Fin d → A) : π z * log (wordWeight E t z) = π z * ∑ i, log (t (z i)) := by
    rcases (hp.nn z).eq_or_lt with h|h
    · rw [← h,zero_mul,zero_mul]
    rw [wordWeight,ite_eq_left (he z h),log_prod (fun i _ => (hz z h i).ne')]
  have hg := gibbs hp hn hr
  simp_rw [hl] at hg
  rw [← freq_average (π:=π) hd (fun a => log (t a))]
  exact hg

theorem split_word (hd : 0 < d) (hp : Law π) (he : ∀ z, 0 < π z → E z)
    (hw : Law w) (hs : ∀ a, 0 < freq π a → 0 < w a) :
    let v := freq π
    let c := chance E (tilt v w)
    0 < c ∧ entropy π - (d:ℝ)/2 * entropy v ≤
      log c - (d:ℝ)/2 * (∑ a, v a * log (w a)) - (d:ℝ)/2 * hell v w := by
  have hv := freq_law hp hd
  obtain ⟨hc,h⟩ := word_entropy hd hp he (tilt_law hv hs) (tilt_pos hv hs)
  refine ⟨hc,?_⟩
  linarith only [h,mul_le_mul_of_nonneg_left (tilt_log hv hw hs) (Nat.cast_nonneg (α:=ℝ) d)]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.word_entropy
#print axioms PaperB.Overlap107.split_word
