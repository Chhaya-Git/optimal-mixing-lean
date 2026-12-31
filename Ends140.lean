module
public import Segments140
public import Center140
public import Left140

@[expose] public section

/-! Existence of the two extremal integer palettes with their exact tests and spacing. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Results110 Filter
variable {d a b q : ℕ}

def negative140 (d q : ℕ) := band140 d q ∧ Draw84.rate d q ≤ -1/(q:ℝ)

structure endpoints140 (d a b : ℕ) : Prop where
  lower : IsGreatest {q | positive137 d q} a
  upper : IsLeast {q | negative140 d q} b
  gap : a+1 = b ∨ a+2 = b
  pos : ∀ q, band140 d q → q ≤ a → positive137 d q
  rapid : ∀ q, b ≤ q → q ≤ 2*d → Q d q
  between : a+2 = b → Draw84.BetweenTests d (a+1)

theorem order140 (hl : 10^36 ≤ log (d:ℝ)) (ha : positive137 d a) (hb : negative140 d b) :
    a < b := by
  by_contra! h
  have ht := ha.2.2.trans ((rate_anti140 hl hb.1 ⟨ha.1,ha.2.1⟩ h).trans hb.2)
  exact (not_lt.mpr ht) (lt_trans (div_neg_of_neg_of_pos (by norm_num)
    (Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) hb.1.1))) (exp_pos _))

theorem lower_exists140 (hl : 10^36 ≤ log (d:ℝ)) : ∃ q, positive137 d q := by
  obtain ⟨q,hq,h₁,h₂⟩ := round140 hl
  have hb := abs_le.mpr ⟨(by norm_num : -(1/10:ℝ) ≤ 9/100).trans h₁,h₂⟩
  exact ⟨q,hq,hb,left140 hq hl hb h₁⟩

theorem upper_exists140 (hl : 10^36 ≤ log (d:ℝ)) :
    negative140 d ⌈(d:ℝ)/(log d - 2*log (log d) + log 2)⌉₊ := by
  obtain ⟨hq,hb,hs⟩ := center_test140 hl
  exact ⟨⟨hq,hb⟩,hs⟩

theorem endpoints_exist140 (hl : 10^36 ≤ log (d:ℝ)) : ∃ a b, endpoints140 d a b := by
  obtain ⟨a,b,ha,hb,hg,hp,hr,he⟩ := segments140 hl (lower_exists140 hl) ⟨_,upper_exists140 hl⟩
  refine ⟨a,b,⟨ha,?_⟩,⟨hb,?_⟩,hg,hp,hr,he⟩
  · intro q hq
    have hqb := order140 hl hq hb
    by_contra! h
    have e := he (by omega)
    have ee := e.2.2.2.2.2
    rw [show a+1=q by omega] at ee
    exact ee.not_ge hq.2.2
  intro q hq
  have haq := order140 hl ha hq
  by_contra! h
  have e := he (by omega)
  have ee := e.2.2.2.2.1
  rw [show a+1=q by omega,←neg_div] at ee
  exact ee.not_ge hq.2

theorem endpoints140.unique {a' b' : ℕ} (h : endpoints140 d a b) (h' : endpoints140 d a' b') :
    a = a' ∧ b = b' := ⟨h.lower.unique h'.lower,h.upper.unique h'.upper⟩

theorem endpoints140.upper_le (h : endpoints140 d a b) (hl : 10^36 ≤ log (d:ℝ)) :
    b ≤ ⌈(d:ℝ)/(log d - 2*log (log d) + log 2)⌉₊ := h.upper.2 (upper_exists140 hl)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.order140
#print axioms PaperB.Overlap107.lower_exists140
#print axioms PaperB.Overlap107.upper_exists140
#print axioms PaperB.Overlap107.endpoints_exist140
#print axioms PaperB.Overlap107.endpoints140.unique
#print axioms PaperB.Overlap107.endpoints140.upper_le
