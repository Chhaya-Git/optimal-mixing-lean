module
public import GraphSmall115
public import GraphOrbitMean115
public import PairGapExp115

@[expose] public section

/-! Exponential upper tail for the number of isolated colourings,
and removal of a fixed balance restriction in mean and probability. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {d q m : ℕ}
open Filter

def Y115 (q : ℕ) (G : Network V) : ℝ :=
  (univ.filter fun c : V → Fin q => frozen115 G c).card

def Z115 (q : ℕ) (ε : ℝ) (G : Network V) : ℝ :=
  (univ.filter fun c : V → Fin q =>
    frozen115 G c ∧ ∀ i, |emp115 c i - 1/(q:ℝ)| < ε).card

theorem yz115 (q : ℕ) (ε : ℝ) (G : Network V) :
    Y115 q G - Z115 q ε G =
      ((univ.filter fun c : V → Fin q => frozen115 G c ∧ away115 ε (emp115 c)).card : ℝ) := by
  unfold Y115 Z115
  rw [←sum_boole,←sum_boole,←sum_boole,←sum_sub_distrib]
  refine sum_congr rfl fun c _ => ?_
  by_cases hf : frozen115 G c
  · simp only [hf,true_and,ite_true,away115]
    by_cases h : ∀ i, |emp115 c i - 1/(q:ℝ)| < ε
    · have ht : ¬∃ i, ε ≤ |emp115 c i - 1/(q:ℝ)| := fun ⟨i,hi⟩ => (h i).not_ge hi
      rw [ite_eq_left h,ite_eq_right ht,sub_self]
    rw [ite_eq_right h]
    push Not at h
    rw [ite_eq_left h,sub_zero]
  simp [hf]

theorem mean_yz115 (V : Type) [Fintype V] (d q : ℕ) (ε : ℝ) :
    (∑ G ∈ EnsembleY50.ensemble V d, (Y115 q G - Z115 q ε G)) /
      (EnsembleY50.ensemble V d).card = frozenMass115 V d q (away115 ε) := by
  rw [frozenMass115,graphMean_eq115]
  simp only [yz115]
  refine congrArg (fun a : ℝ => a / (EnsembleY50.ensemble V d).card)
    (sum_congr rfl fun G _ => ?_)
  apply congrArg Nat.cast
  apply congrArg Finset.card
  ext c
  simp only [mem_filter]

theorem markov115 (d : ℕ) {A : Type} [Fintype A]
    (P : Network V → (V → A) → Prop) (r : ℝ) :
    r * EnsembleY50.uniform d
      (fun G : Network V => r ≤ ((univ.filter fun c : V → A => P G c).card:ℝ)) ≤
      graphMean115 d P := by
  rw [graphMean_eq115,EnsembleY50.uniform,←sum_boole,←mul_div_assoc,mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun G _ => ?_) (by positivity)
  split
  · next h => rw [mul_one]; exact h
  rw [mul_zero]
  exact Nat.cast_nonneg _

theorem first_upper115 (hq : 3 ≤ q) (hd : q-1 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in evenSizes115 d,
      graphMean115 d (frozen115 (V:=Fin n) (q:=q)) ≤
        exp ((n:ℝ)*(Draw84.rate d q+δ)) := by
  have hu := (penalty_eventual115 q d (exp (4*(d:ℝ)^2))
    (show 0 < 2*δ by positivity)).filter_mono (evenSizes115.le d)
  filter_upwards [evenSizes115.room d,hu] with n hn hb
  obtain ⟨hn,m,hm⟩ := hn
  have ht := graph_first115 (V:=Fin n) (m:=m) (by rwa [Fintype.card_fin])
    (by rwa [Fintype.card_fin]) hq hd
  rw [Fintype.card_fin] at ht
  have h := mul_le_mul_of_nonneg_left ht (exp_pos (4*(d:ℝ)^2)).le
  rw [←mul_assoc,←exp_add,neg_mul,add_neg_cancel,exp_zero,one_mul] at h
  refine h.trans ?_
  have hl := hb (Draw84.rate d q + 2*δ)
  rw [add_sub_cancel_right,show Draw84.rate d q + 2*δ - 2*δ/2 = Draw84.rate d q + δ by ring] at hl
  exact hl

theorem upper_tail115 (hq : 3 ≤ q) (hd : q-1 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in evenSizes115 d,
      EnsembleY50.uniform d (fun G : Network (Fin n) =>
        exp ((n:ℝ)*(Draw84.rate d q + δ)) ≤ Y115 q G) ≤ exp (-(n:ℝ)*(δ/2)) := by
  filter_upwards [first_upper115 hq hd (half_pos hδ)] with n hn
  apply le_of_mul_le_mul_left _ (exp_pos ((n:ℝ)*(Draw84.rate d q + δ)))
  refine ((markov115 d (frozen115 (V:=Fin n) (q:=q)) _).trans hn).trans_eq ?_
  rw [←exp_add]
  congr 1
  ring

end PaperB.Overlap107
#print axioms PaperB.Overlap107.yz115
#print axioms PaperB.Overlap107.mean_yz115
#print axioms PaperB.Overlap107.markov115
#print axioms PaperB.Overlap107.first_upper115
#print axioms PaperB.Overlap107.upper_tail115
