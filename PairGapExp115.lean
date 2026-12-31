module
public import PairGap115

@[expose] public section

/-! For fixed alphabets and degree the two polynomial factors cost at
most half the variational gap for all sufficiently large vertex counts.
This remains true with a fixed additional factor for conditioning. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Filter
set_option maxHeartbeats 1500000
variable {d q : ℕ}

theorem penalty_eventual115 (a d : ℕ) (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ R : ℝ,
      C * (penalty115 a d n * exp ((n:ℝ)*(R-δ))) ≤ exp ((n:ℝ)*(R-δ/2)) := by
  have h := (loss_decay115 (a*a^d) (a*a) d (half_pos hδ)).const_mul C
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with n hn
  intro R
  change C * (penalty115 a d n * exp (-(n:ℝ)*(δ/2))) < 1 at hn
  have hu := mul_le_mul_of_nonneg_right hn.le (exp_pos ((n:ℝ)*(R-δ/2))).le
  rw [one_mul,mul_assoc,mul_assoc,←exp_add] at hu
  rw [show -(n:ℝ)*(δ/2)+(n:ℝ)*(R-δ/2) = (n:ℝ)*(R-δ) by ring] at hu
  exact hu

theorem pair_exp115 (hq : 3 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q)
    {U : Set (OneData114 d q)} (hu : IsOpen U)
    (hc : (oneFlat114 q,oneWord114 d) ∈ U)
    {W : Set (Data114 d q)} (hw : IsOpen W)
    (hp : (flat114 q,productWord114 d) ∈ W) :
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ ∃ n₀ : ℕ,
      ∀ (V J : Type) [Fintype V] [Nonempty V] [Fintype J] (e : J × Bool ≃ V × Fin d),
      n₀ ≤ Fintype.card V →
      pairMean115 e (singleSet115 V d q Uᶜ) ≤
        exp ((Fintype.card V:ℝ)*(Draw84.rate d q-δ)) ∧
      pairMean115 e (pairedSet115 V d q {Z | Z ∉ W ∧ near114 Z.1 ε}) ≤
        exp ((Fintype.card V:ℝ)*(2*Draw84.rate d q-δ)) := by
  obtain ⟨ε,δ,hε,hδ,hbnd⟩ := pair_gaps115 hq hl hb hs hu hc hw hp
  obtain ⟨n₀,hn⟩ := eventually_atTop.1 ((penalty_eventual115 q d 1 hδ).and
    (penalty_eventual115 (q*q) d 1 hδ))
  refine ⟨ε,δ/2,hε,half_pos hδ,n₀,?_⟩
  intro V J _ _ _ e hV
  obtain ⟨ha,hb'⟩ := hbnd V J e
  obtain ⟨hc',hd'⟩ := hn _ hV
  exact ⟨ha.trans (by simpa only [one_mul] using hc' (Draw84.rate d q)),
    hb'.trans (by simpa only [one_mul] using hd' (2*Draw84.rate d q))⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.penalty_eventual115
#print axioms PaperB.Overlap107.pair_exp115
