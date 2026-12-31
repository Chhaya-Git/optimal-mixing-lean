module
public import Paley124

@[expose] public section

/-! Positive probability of exponentially many balanced frozen colourings, directly for the uniform simple regular graph. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter SlotsBF50

theorem graph_chance124 {d q : ℕ} (hq : 3 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q) :
    ∃ δ a p : ℝ, 0 < δ ∧ 0 < a ∧ 0 < p ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      ∀ᶠ n in evenSizes115 d, p ≤ EnsembleY50.uniform d
        (fun G : Network (Fin n) => a ≤ exp (-((n:ℝ)*Draw84.rate d q)) * Z115 q ε G) := by
  have H := scale_of_band hq hl rfl rfl hb
  have hd := H.params117.2.2.1
  have hq' : 0 < q := by omega
  obtain ⟨a,ha,n₁,h₁⟩ := H.locals123.1.1
  obtain ⟨δ₁,hδ₁,hfirst⟩ := moments118 hq hl hb hs
  obtain ⟨δ₂,K,hδ₂,hK,hsecond⟩ := moment_upper121 hq hl hb hs
  have hc : 0 < simpleCost124 d q := exp_pos _
  refine ⟨min (min δ₁ δ₂) (1/(2*(q:ℝ))),a/2*simpleCost124 d q/2,
    (a/2*simpleCost124 d q)^2/(4*K),by positivity,by positivity,by positivity,?_⟩
  intro ε he hε
  obtain ⟨hε',he'⟩ := le_min_iff.mp hε
  obtain ⟨hε₁,hε₂⟩ := le_min_iff.mp hε'
  obtain ⟨n₂,h₂⟩ := hfirst ε he hε₁ 0 (a/2) (half_pos ha)
  obtain ⟨n₃,h₃⟩ := hsecond ε he hε₂
  filter_upwards [evenSizes115.room d,
    (eventually_ge_atTop (max (4*q*(2*(d+1)*d)) (max n₁ (max n₂ n₃)))).filter_mono
      (evenSizes115.le d)] with n hn hN
  obtain ⟨hmn,m,hm⟩ := hn
  have hi : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0,hi⟩⟩
  have h : Fintype.card (Fin n)*d = 2*m := by simpa only [Fintype.card_fin] using hm
  let e : Deals (Fin n) d m := Fintype.equivOfCardEq (SlotsBF50.size h)
  simp only [max_le_iff] at hN
  obtain ⟨hbig,hV₁,hV₂,hV₃⟩ := hN
  rw [←Fintype.card_fin n] at hbig hmn hV₁ hV₂ hV₃
  refine graph_paley124 e hd hq' h hmn hbig he' ((n:ℝ)*Draw84.rate d q)
    (half_pos ha) hK ?_ ?_
  · have hnear := (h₂ (Fin n) (Fin m) e hV₂).1
    have hx := h₁ (Fin n) (Fin m) e hV₁
    simp only [pow_zero,one_mul,neg_mul,Fintype.card_fin] at hnear
    linarith only [(abs_lt.mp hnear).1,hx]
  have hy := (h₃ (Fin n) (Fin m) e hV₃).2
  rw [show -(2*((n:ℝ)*Draw84.rate d q)) = -(n:ℝ)*(2*Draw84.rate d q) by ring]
  simpa only [Fintype.card_fin] using hy

end PaperB.Overlap107
#print axioms PaperB.Overlap107.graph_chance124
