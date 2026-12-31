module
public import Union93
public import Window93
public import Simultaneous91

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Tables92
open Real Finset EnsembleY50 Penalty87

/-- The first clause requires the sign test at q. The second holds
throughout the band, with no sign test. The same G has both properties
simultaneously for all the relevant palette sizes. -/
def countBoth {V : Type*} [Fintype V] (d : ℕ) (C₀ B : ℝ) (G : Network V) : Prop :=
  (∀ q, Penalty87.eligible d (log d) q → countA d q (log d) C₀ B G) ∧
  (∀ q, inBand d q → countB q (log d) C₀ (margin B) (fraction B) G)

/-- Finite simultaneous version of the §7 counting lemma. -/
theorem counting {V : Type*} [Fintype V] {d : ℕ} {C₀ B : ℝ}
    (hh : Even (Fintype.card V*d)) (hd : 1 < d)
    (hn : (d:ℝ)^6*log d ≤ Fintype.card V)
    (hB : 1 < B) (hl : 10^10*(1+2*B) ≤ log (log d))
    (hc : 4*C₀ ≤ log (log d)) :
    uniform d (fun G : Network V => ¬ countBoth d C₀ B G) ≤
      11*(d:ℝ)^3/Fintype.card V := by
  have hd' : (1:ℝ) < d := by exact_mod_cast hd
  have hp := log_pos hd'
  have hv : (0:ℝ) < Fintype.card V :=
    (mul_pos (pow_pos (by linarith : (0:ℝ) < d) 6) hp).trans_le hn
  let _ : Nonempty V := Fintype.card_pos_iff.mp (Nat.cast_pos.mp hv)
  have hs : 100 ≤ log (log d) := by linarith only [hl,hB]
  have ht : 1 ≤ log (d:ℝ) := by linarith only [hs, log_le_sub_one_of_pos hp]
  let P (q : ℕ) (G : Network V) :=
    inBand d q ∧ ¬countB q (log d) C₀ (margin B) (fraction B) G
  have ha := count_a_simultaneous hh hd hn hB (by linarith only [hl,hB]) hc
  have hb (q : ℕ) (_hq : q ∈ Icc 1 d) :
      uniform d (P q) ≤ (q:ℝ)*exp (-(Fintype.card V:ℝ)*log d) := by
    by_cases hw : inBand d q
    · simpa only [P,hw,true_and] using explicit_b hh hd hn hB hl hc hw
    · simp only [uniform,P,hw,false_and,filter_false,card_empty,Nat.cast_zero,zero_div]
      positivity
  have cover (G : Network V) (hG : ¬countBoth d C₀ B G) :
      (∃ q, Penalty87.eligible d (log d) q ∧ ¬countA d q (log d) C₀ B G) ∨
      ∃ q ∈ Icc 1 d, P q G := by
    by_cases h : ∀ q, Penalty87.eligible d (log d) q → countA d q (log d) C₀ B G
    · have h' : ¬ ∀ q, inBand d q → countB q (log d) C₀ (margin B) (fraction B) G :=
        fun h' => hG ⟨h,h'⟩
      push Not at h'
      obtain ⟨q,hw,he⟩ := h'
      exact Or.inr ⟨q,band_size hd hs hw,hw,he⟩
    · push Not at h
      exact Or.inl h
  refine (UnionH50.two d cover).trans ((add_le_add ha (union93 hd'.le ht P hb)).trans_eq ?_)
  ring

end PaperB.Tables92
#print axioms PaperB.Tables92.counting
