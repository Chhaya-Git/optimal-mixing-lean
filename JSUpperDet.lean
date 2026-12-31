module
public import JSUpperCount

@[expose] public section
noncomputable section
-- Ratio132
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1900000

open Filter

private theorem compare132ratio {a b K x y u v η : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hK : 0 < K) (he : 0 < η)
    (hx : b ≤ x) (hy : a ≤ y) (hv : 0 ≤ v) (hv' : v ≤ K)
    (hxy : |x-y| < η) (huv : |u-v| < η) :
    |u/x^2 - v/y^2| ≤ η*(1/b^2 + K/(b*a)*(1/b+1/a)) := by
  have hpx := hb.trans_le hx
  have hpy := ha.trans_le hy
  rw [show u/x^2 - v/y^2 = (u-v)/x^2 - v* (x-y)/(x*y)*(1/x+1/y) by
    field_simp; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_div,abs_of_nonneg (sq_nonneg x),abs_mul,abs_div,abs_mul,
    abs_of_nonneg hv,abs_of_pos (mul_pos hpx hpy),
    abs_of_pos (show 0 < 1/x+1/y by positivity)]
  calc
    _ ≤ η/b^2 + K*η/(b*a)*(1/b+1/a) := by gcongr
    _ = _ := by ring

theorem WideScale.ratio132 {d q : ℕ} {ℓ r : ℝ} (H : WideScale d q ℓ r) :
    Tendsto (fun n => gaussianRatio132 d q n - local130 d q n)
      (evenSizes115 d) (nhds 0) := by
  obtain ⟨a,ha,n₁,h₁⟩ := H.locals123.1.1
  obtain ⟨a',ha',n₂,h₂⟩ := H.locals123.2.1
  obtain ⟨K,hK,n₃,h₃⟩ := H.locals123.2.2
  refine Metric.tendsto_nhds.mpr ?_
  intro γ hγ
  let b := a/2
  have hb : 0 < b := half_pos ha
  let L := 1/b^2 + K/(b*a)*(1/b+1/a)
  have hL : 0 < L := by unfold L; positivity
  let η := γ/2/L
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [even_eventually125 d,
    (eventually_ge_atTop (1+n₁+n₂+n₃)).filter_mono (evenSizes115.le d),
    Metric.tendsto_nhds.mp H.one_model120.change132 (min η b) (lt_min hη hb),
    Metric.tendsto_nhds.mp H.two_model120.change132 η hη] with n hn hn' h₄ h₅
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have hl₁ := h₁ (Fin n) _ (deal125 hn) (by rw [Fintype.card_fin]; omega)
  have hl₂ := h₂ (Fin n) _ (deal125 hn) (by rw [Fintype.card_fin]; omega)
  have hl₃ := h₃ (Fin n) _ (deal125 hn) (by rw [Fintype.card_fin]; omega)
  rw [Real.dist_eq,sub_zero,abs_sub_comm,lt_min_iff] at h₄
  rw [Real.dist_eq,sub_zero,abs_sub_comm] at h₅
  rw [Real.dist_eq,sub_zero]
  refine (compare132ratio ha hb hK hη ?_ hl₁ (ha'.le.trans hl₂) hl₃ h₄.1 h₅).trans_lt ?_
  · have ht := (abs_lt.mp h₄.2).1
    unfold b at *
    linarith only [ht,hl₁]
  change γ/2/L*L < γ
  rw [div_mul_cancel₀ _ hL.ne']
  exact half_lt_self hγ

end PaperB.Overlap107

-- Main132
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1900000

open Filter EnsembleY50

theorem WideScale.pass132 {d q : ℕ} {ℓ r : ℝ} (H : WideScale d q ℓ r) :
    upper130 d q (gaussianRatio132 d q) ↔ upper130 d q (local130 d q) := by
  refine ⟨fun h => pass_upper130 h ?_,fun h => pass_upper130 h H.ratio132⟩
  simpa only [neg_sub,neg_zero] using H.ratio132.neg

end PaperB.Overlap107

-- Transfer133
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1900000

variable {C V J : Type} [Fintype C] [Fintype V] [Fintype J]
  {d : ℕ} {N : C → Finset C} {F : C → C → ℝ} {D M : ℝ}
  {μ : marked118 C d → ℝ}

open Filter

theorem WideScale.from_tests133 {d q : ℕ} {ℓ r a b : ℝ} (H : WideScale d q ℓ r)
    (ha : testLimit133 oneN117 (mOne117 q) (oneμ118 d q) a)
    (hb : testLimit133 twoN117 (mTwo117 q) (twoμ118 d q) b)
    (hp : 0 < a) (hu : b/a^2 ≤ full125 (means125 d) (biases125 d q)) :
    upper130 d q (local130 d q) := by
  have h : Tendsto (local130 d q) (evenSizes115 d) (nhds (b/a^2)) :=
    (H.two_model120.transfer133 hb).div ((H.one_model120.transfer133 ha).pow 2) (by positivity)
  intro z hz
  exact h.eventually (gt_mem_nhds (hu.trans_lt hz))

end PaperB.Overlap107

-- Main133
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1900000

variable {C V J : Type} [Fintype C] [Fintype V] [Fintype J]
  {d : ℕ} {N : C → Finset C} {F : C → C → ℝ} {D M : ℝ}
  {μ : marked118 C d → ℝ}

open Filter

theorem WideScale.both133 {d q : ℕ} {ℓ r : ℝ} (H : WideScale d q ℓ r) :
    characteristicLimit133 oneN117 (mOne117 q) (oneμ118 d q) ∧
    characteristicLimit133 twoN117 (mTwo117 q) (twoμ118 d q) := by
  have hq := H.params117.1
  have hd : q ≤ d := by exact_mod_cast (show (q:ℝ) ≤ d by linarith only [H.dp,H.qp])
  exact ⟨H.one_model120.limit133 (one_peaks118 hq hd) (one_damped119 hq hd),
    H.two_model120.limit133 (two_peaks118 hq hd) (two_damped119 hq hd)⟩

end PaperB.Overlap107

-- Ratio134
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 350000

open scoped Kronecker

open Matrix Filter

variable {d q : ℕ} {ℓ r : ℝ}

theorem WideScale.params134 (H : WideScale d q ℓ r) : 3 ≤ q ∧ q ≤ d :=
  ⟨H.params117.1,by exact_mod_cast (show (q:ℝ) ≤ d by linarith only [H.dp,H.qp])⟩

theorem WideScale.first134_pos (H : WideScale d q ℓ r) : 0 < first134 d q := by
  obtain ⟨hq,hd⟩ := H.params134
  exact H.one_model120.constant_pos134 (one_peaks118 hq hd) (one_damped119 hq hd)

theorem WideScale.second134_pos (H : WideScale d q ℓ r) : 0 < second134 d q := by
  obtain ⟨hq,hd⟩ := H.params134
  exact H.two_model120.constant_pos134 (two_peaks118 hq hd) (two_damped119 hq hd)

theorem WideScale.ratio_limit134 (H : WideScale d q ℓ r) :
    Tendsto (local130 d q) (evenSizes115 d) (nhds (ratio134 d q)) := by
  obtain ⟨hq,hd⟩ := H.params134
  exact (H.two_model120.local134 (two_peaks118 hq hd) (two_damped119 hq hd)).div
    ((H.one_model120.local134 (one_peaks118 hq hd) (one_damped119 hq hd)).pow 2)
    (pow_ne_zero 2 H.first134_pos.ne')

theorem WideScale.pair_det134 (H : WideScale d q ℓ r) :
    ratio134 d q ^ 2 * pairDet134 d q = 1 := by
  obtain ⟨hq,hd⟩ := H.params134
  let θ := theta116 d (q-1)
  let B := oriented134 (@oneN117 q)
  have : Nonempty B := H.one_model120.nonempty134
  have h₁ := H.one_model120.index134 (one_peaks118 hq hd) (one_damped119 hq hd)
    (jump_sym134 θ) (Equiv.refl (oriented134 (@oneN117 q)))
    (transfer134 (@oneN117 q) (jump116 θ)) (fun _ _ => rfl) (right134 q θ)
  have h₂ := H.two_model120.index134 (two_peaks118 hq hd) (two_damped119 hq hd)
    (pair_jump_sym134 θ) (Equiv.refl (oriented134 (@twoN117 q)))
    (transfer134 (@twoN117 q) (pairJump117 θ)) (fun _ _ => rfl) (pair_right134 q θ)
  rw [combine134 q ((d:ℝ)-1) θ] at h₂
  exact split_det134 H.first134_pos h₁ h₂

end PaperB.Overlap107

-- Main134
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1900000

open Filter

theorem WideScale.upper134 {d q : ℕ} {ℓ r : ℝ} (H : WideScale d q ℓ r)
    (h : determinantBound134 d q) : upper130 d q (local130 d q) := by
  have hpos : 0 < ratio134 d q := div_pos H.second134_pos (pow_pos H.first134_pos _)
  have hd := H.pair_det134
  have hdet : 0 < pairDet134 d q :=
    pos_of_mul_pos_right (hd.trans_gt zero_lt_one) (sq_nonneg _)
  have hl : ratio134 d q ≤ full125 (means125 d) (biases125 d q) :=
    (sq_le_sq₀ hpos.le (exp_pos _).le).mp
      ((mul_le_mul_iff_left₀ hdet).mp (hd.trans_le h))
  intro z hz
  exact H.ratio_limit134.eventually (gt_mem_nhds (hl.trans_lt hz))

end PaperB.Overlap107

-- Entry135
open scoped Classical

namespace PaperB.Overlap107

open Real

set_option maxHeartbeats 1600000

theorem WideScale.kernel_decay135 {d q : ℕ} {ℓ r : ℝ} (H : WideScale d q ℓ r) :
    ∃ b C : ℝ, 0 < b ∧ (d:ℝ)*b^2 = 1/4 ∧
      ∀ n : ℕ, 1 ≤ n → ∀ i j, |(kernel134 q (theta116 d (q-1)) ^ n) i j| ≤ C*b^n := by
  obtain ⟨b,_,hb,he,_⟩ := H.geometric116
  have hq : 2 ≤ q := le_trans (by decide) H.params134.1
  have hd : 1 ≤ (d:ℝ) := by linarith only [H.dp,H.many]
  have hp : 0 < (d:ℝ) := by linarith only [hd]
  have hx := H.qp
  have hb' : b ≤ 1 := by
    nlinarith only [le_mul_of_one_le_left (sq_nonneg b) hd,he]
  have ht : |theta116 d (q-1)| ≤ b^2/2 := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [H.theta116_small.1,H.theta116_small.2,he]
  have hsmall : (d:ℝ)*(4/(q:ℝ))^2 ≤ 1/16 := by
    have hr : r ≤ ℓ^2 := H.high.trans (by nlinarith only [H.lp])
    rw [H.eqn,show r*q*(4/(q:ℝ))^2 = 16*r/q by field_simp; ring]
    have h1 : 16*r/q ≤ 16*ℓ^2/q := div_le_div_of_nonneg_right
      (by linarith only [hr]) hx.le
    rw [show 16*ℓ^2/q = (4/9)*(36*ℓ^2/q) by ring] at h1
    linarith only [h1,H.theta116_small.2]
  have ha : |base116 q (theta116 d (q-1))| ≤ b/2 := by
    refine H.transitions116.2.2.trans ?_
    apply le_of_sq_le_sq _ (by positivity)
    apply le_of_mul_le_mul_left _ hp
    linarith only [hsmall,he]
  exact ⟨b,columnSize116 q,hb,he,entry135 hq hb hb' ha ht⟩

end PaperB.Overlap107

-- Decay135
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1900000

open Matrix Filter

open scoped Kronecker

variable {d q : ℕ} {ℓ r : ℝ}

theorem WideScale.interaction_decay135 (H : WideScale d q ℓ r) : decays135 (interaction135 d q) := by
  obtain ⟨b,C,hb,he,hi⟩ := H.kernel_decay135
  have hd : 1 ≤ (d:ℝ) := by linarith only [H.many,H.dp]
  have hh (n : ℕ) (hn : 1 ≤ n) (i j : oriented134 (@oneN117 q) × oriented134 (@oneN117 q)) :
      |((interaction135 d q)^n) i j| ≤ C^2*((1:ℝ)/4)^n := by
    have h₁ := hi n hn i.1 j.1
    have h₂ := hi n hn i.2 j.2
    have h₃ := mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)
    rw [interaction_pow135,Matrix.smul_apply,Matrix.kroneckerMap_apply,smul_eq_mul,abs_mul,
      abs_mul,abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hd) _)]
    refine (mul_le_mul (pow_le_pow_left₀ (sub_nonneg.mpr hd) (sub_le_self _ zero_le_one) n)
      h₃ (by positivity) (by positivity)).trans_eq ?_
    rw [←he,mul_pow,pow_right_comm b 2 n]
    ring
  intro i j
  apply (summable_nat_add_iff 1).mp
  have h := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num : (1:ℝ)/4 < 1)).mul_left (C^2)
  exact Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => hh (n+1) (by omega) i j)
    ((summable_nat_add_iff 1).mpr h)

end PaperB.Overlap107

-- Identity135
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1900000

open Filter

variable {d q : ℕ} {ℓ r : ℝ}

theorem WideScale.cycle_det135 (H : WideScale d q ℓ r) :
    full125 (means125 d) (biases125 d q)^2 * pairDet134 d q = 1 := by
  have hq := H.params134.1
  rw [← pair_value135 d q (by omega)]
  exact logdet135 H.interaction_decay135

theorem WideScale.exact135 (H : WideScale d q ℓ r) :
    ratio134 d q = full125 (means125 d) (biases125 d q) := by
  have hpos : 0 < ratio134 d q := div_pos H.second134_pos (pow_pos H.first134_pos _)
  have hd := H.pair_det134
  have hdet : 0 < pairDet134 d q :=
    pos_of_mul_pos_right (hd.trans_gt zero_lt_one) (sq_nonneg _)
  have he := mul_right_cancel₀ hdet.ne' (hd.trans H.cycle_det135.symm)
  exact (sq_eq_sq₀ hpos.le (show 0 ≤ full125 (means125 d) (biases125 d q) from
    (exp_pos _).le)).mp he

theorem WideScale.sharp135 (H : WideScale d q ℓ r) :
    Tendsto (local130 d q) (evenSizes115 d) (nhds (full125 (means125 d) (biases125 d q))) :=
  H.exact135 ▸ H.ratio_limit134

theorem WideScale.upper135 (H : WideScale d q ℓ r) :
    upper130 d q (local130 d q) := H.upper134 H.cycle_det135.ge

end PaperB.Overlap107
