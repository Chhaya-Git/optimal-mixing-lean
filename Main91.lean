module
public import Paper91

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Penalty87
open Real EnsembleY50 PaperB.Draw84
variable {V : Type*} [Fintype V]

theorem exponential_cost {n d Q : ℝ} (hn : 0 < n) (hq : 0 ≤ Q) (hd : Q+1 ≤ d) :
    8*d^3/n + Q*exp (-n/(2*(Q+1))) ≤ 10*d^3/n := by
  have hq' : 0 < Q+1 := by positivity
  have hd' : 1 ≤ d := by linarith
  have he : exp (-n/(2*(Q+1))) ≤ 2*(Q+1)/n := by
    rw [neg_div,exp_neg,← one_div,div_le_div_iff₀ (exp_pos _) hn]
    have hl := add_one_le_exp (n/(2*(Q+1)))
    have ht := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*(Q+1) by positivity)
    rw [mul_add,mul_div_cancel₀ _ (by positivity)] at ht
    linarith
  have hm := mul_le_mul_of_nonneg_left he hq
  have h₁ : Q*(Q+1) ≤ d^3 := by
    apply le_trans _ (pow_le_pow_right₀ hd' (by decide : 2 ≤ 3))
    rw [sq]
    exact mul_le_mul (by linarith) hd hq'.le (by linarith)
  apply (add_le_add le_rfl hm).trans
  field_simp
  linarith only [h₁]

/-- Uniform simple regular graphs. This proves only part (a) of the
counting lemma. The hypotheses specify an explicit sufficient degree
and the upper side of the transition band. -/
theorem lemma_count_a {d q : ℕ} {C₀ B : ℝ}
    (hh : Even (Fintype.card V*d)) (hd : 1 < d) (hq : 2 ≤ q)
    (hn : (d:ℝ)^6*log d ≤ Fintype.card V)
    (hB : 1 < B)
    (hl : 600*(1+2*B) ≤ log (log d))
    (hc : 4*C₀ ≤ log (log d))
    (hb : |(d:ℝ)/q - (log d - 2*log (log d) + log 2)| ≤ 1/10)
    (hs : rate d q ≤ -1/(q:ℝ)) :
    uniform d (fun G : Network V => ¬countA d q (log d) C₀ B G) ≤
      10*(d:ℝ)^3/Fintype.card V := by
  obtain ⟨Q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  obtain ⟨M,hM⟩ := hh
  have hd' : (1:ℝ) < d := by exact_mod_cast hd
  have hp := log_pos hd'
  have hv : (0:ℝ) < Fintype.card V := lt_of_lt_of_le
    (mul_pos (pow_pos (by linarith : (0:ℝ)<d) _) hp) hn
  let _ : Nonempty V := Fintype.card_pos_iff.mp (Nat.cast_pos.mp hv)
  have a : BandData V d M Q (log d) C₀ B :=
    ⟨by omega,hn,exp_log (by linarith),hp,by linarith,hl,hc,by simpa using hb,by simpa using hs⟩
  have hQ : 32 ≤ Q := by exact_mod_cast a.ratios.1
  apply le_trans _ (exponential_cost hv (Nat.cast_nonneg Q) a.ratios.2.1)
  apply le_trans _ a.all_palettes
  exact uniform_sub d fun G h h' => h (all_to_count hQ G h')

end PaperB.Penalty87
#print axioms PaperB.Penalty87.lemma_count_a
