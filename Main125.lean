module
public import Small125

@[expose] public section

/-! A conditional exponential lower bound. The remaining count and cycle limits are explicit in data125. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter EnsembleY50

theorem many_if125 {d q : ℕ} (hq : 3 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ → data125 d q ε →
      ∀ γ : ℝ, 0 < γ →
      Tendsto (fun n => EnsembleY50.uniform d (fun G : Network (Fin n) =>
        Y115 q G ≤ exp ((n:ℝ)*(Draw84.rate d q - γ)))) (evenSizes115 d) (nhds 0) := by
  obtain ⟨δ,hδ,h⟩ := small_count125 hq hl hb hs
  refine ⟨δ,hδ,?_⟩
  intro ε he hε hx γ hγ
  refine tendsto_order.mpr ⟨fun a ha =>
    Eventually.of_forall (fun n => ha.trans_le (uniform_nn115 d _)),?_⟩
  intro η hη
  obtain ⟨z,hz,hz'⟩ := h ε he hε hx η hη
  have hdec : Tendsto (fun n : ℕ => exp (-((n:ℝ)*γ))) atTop (nhds 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hγ))
  filter_upwards [hz',(hdec.eventually (gt_mem_nhds hz)).filter_mono
    (evenSizes115.le d)] with n hn hu
  refine lt_of_le_of_lt ?_ hn
  unfold EnsembleY50.uniform
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (by positivity)
  intro G hG
  refine mem_filter.mpr ⟨(mem_filter.mp hG).1,?_⟩
  refine (mul_le_mul_of_nonneg_left (mem_filter.mp hG).2
    (exp_pos (-((n:ℝ)*Draw84.rate d q))).le).trans ?_
  rw [←exp_add,show -((n:ℝ)*Draw84.rate d q) + n*(Draw84.rate d q - γ) = -(n*γ) by ring]
  exact hu.le

end PaperB.Overlap107
#print axioms PaperB.Overlap107.many_if125
