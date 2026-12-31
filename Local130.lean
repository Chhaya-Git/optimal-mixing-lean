module
public import Ratio130

@[expose] public section

/-! The raw moment ratio differs from the ratio of the two central local
means by a quantity tending to zero. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Filter
set_option maxHeartbeats 1800000

def local130 (d q n : ℕ) :=
  localMean118 (Fin n) (Fin (n*d/2)) twoN117 (mTwo117 q) (twoμ118 d q) /
    (localMean118 (Fin n) (Fin (n*d/2)) oneN117 (mOne117 q) (oneμ118 d q))^2

private theorem compare130 {a b K x y u v η : ℝ}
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

theorem local_ratio130 {d q : ℕ} (hq : 3 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      Tendsto (fun n => ratio126 d q ε n - local130 d q n) (evenSizes115 d) (nhds 0) := by
  have H := scale_of_band hq hl rfl rfl hb
  obtain ⟨a,ha,n₁,h₁⟩ := H.locals123.1.1
  obtain ⟨a',ha',n₂,h₂⟩ := H.locals123.2.1
  obtain ⟨K,hK,n₃,h₃⟩ := H.locals123.2.2
  obtain ⟨δ₁,b,hδ₁,hb',hf⟩ := first_floor125 hq hl hb hs
  obtain ⟨δ₂,hδ₂,hm⟩ := moments118 hq hl hb hs
  refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,?_⟩
  intro ε he hε
  obtain ⟨n₄,h₄⟩ := hf ε he (le_min_iff.mp hε).1
  refine Metric.tendsto_nhds.mpr ?_
  intro γ hγ
  let L := 1/b^2 + K/(b*a)*(1/b+1/a)
  have hL : 0 < L := by unfold L; positivity
  let η := γ/2/L
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨n₅,h₅⟩ := hm ε he (le_min_iff.mp hε).2 0 η hη
  filter_upwards [even_eventually125 d,
    (eventually_ge_atTop (1+n₁+n₂+n₃+n₄+n₅)).filter_mono (evenSizes115.le d)] with n hn hn'
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have hl₁ := h₁ (Fin n) _ (deal125 hn) (by rw [Fintype.card_fin]; omega)
  have hl₂ := h₂ (Fin n) _ (deal125 hn) (by rw [Fintype.card_fin]; omega)
  have hl₃ := h₃ (Fin n) _ (deal125 hn) (by rw [Fintype.card_fin]; omega)
  have hl₄ := h₄ (Fin n) _ (deal125 hn) (by rw [Fintype.card_fin]; omega)
  have hl₅ := h₅ (Fin n) _ (deal125 hn) (by rw [Fintype.card_fin]; omega)
  simp only [pow_zero,one_mul,neg_mul] at hl₅
  let z := exp (-((Fintype.card (Fin n):ℝ)*Draw84.rate d q))
  have hz : 0 < z := exp_pos _
  have hz' : z^2 = exp (-((Fintype.card (Fin n):ℝ)*(2*Draw84.rate d q))) := by
    unfold z
    rw [sq,←exp_add]
    congr 1
    ring
  rw [←hz'] at hl₅
  rw [Real.dist_eq,sub_zero,ratio126,dite_eq_left hn,
    ←mul_div_mul_left _ _ (pow_pos hz 2).ne',←mul_pow]
  refine (compare130 ha hb' hK hη hl₄ hl₁ (ha'.le.trans hl₂) hl₃ hl₅.1 hl₅.2).trans_lt ?_
  change γ/2/L*L < γ
  rw [div_mul_cancel₀ _ hL.ne']
  exact half_lt_self hγ

end PaperB.Overlap107
#print axioms PaperB.Overlap107.local_ratio130
