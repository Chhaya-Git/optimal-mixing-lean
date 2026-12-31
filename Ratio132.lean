module
public import Change132

@[expose] public section

/-! Replacement of the central ratio while preserving its sharp upper limit. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter

def gaussianRatio132 (d q n : ℕ) :=
  gaussian132 (Fin n) twoN117 (mTwo117 q) (twoμ118 d q) /
    (gaussian132 (Fin n) oneN117 (mOne117 q) (oneμ118 d q))^2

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


theorem Scale.ratio132 {d q : ℕ} {ℓ r : ℝ} (H : Scale d q ℓ r) :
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
#print axioms PaperB.Overlap107.Scale.ratio132
