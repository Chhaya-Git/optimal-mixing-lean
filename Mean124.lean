module
public import UpperGraph124
public import Transfer124

@[expose] public section

/-! The normalized mean stays bounded even after removing the balance restriction. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter SlotsBF50 EnsembleY50

theorem mean_bound124 {d q : ℕ} (hq : 3 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in evenSizes115 d,
      exp (-((n:ℝ)*Draw84.rate d q)) *
        ((∑ G ∈ ensemble (Fin n) d, Y115 q G) / (ensemble (Fin n) d).card) ≤ B := by
  have H := scale_of_band hq hl rfl rfl hb
  have hd := H.params117.2.2.1
  obtain ⟨δ,K,hδ,hK,hh⟩ := moment_upper121 hq hl hb hs
  obtain ⟨n₀,h₀⟩ := hh δ hδ le_rfl
  have hg := gap_mean115 hq H.params117.2.1 hδ
  refine ⟨K/exp (-4*(d:ℝ)^2)+1,by positivity,?_⟩
  filter_upwards [evenSizes115.room d,(eventually_ge_atTop n₀).filter_mono
    (evenSizes115.le d),hg.eventually (gt_mem_nhds one_pos)] with n hn hN ht
  obtain ⟨hmn,m,hm⟩ := hn
  have hi : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0,hi⟩⟩
  have h : Fintype.card (Fin n)*d = 2*m := by simpa only [Fintype.card_fin] using hm
  let e : Deals (Fin n) d m := Fintype.equivOfCardEq (SlotsBF50.size h)
  rw [←Fintype.card_fin n] at hN hmn
  have hv := mul_le_mul_of_nonneg_left (upper_graph124 hd h hmn e q δ)
    (exp_pos (-((n:ℝ)*Draw84.rate d q))).le
  have hu := (h₀ (Fin n) (Fin m) e hN).1
  rw [Fintype.card_fin,neg_mul] at hu
  have hz := hv.trans hu
  rw [mul_left_comm,mul_comm (exp (-4*(d:ℝ)^2))] at hz
  have ha := (le_div_iff₀ (exp_pos _)).mpr hz
  simp only [sum_sub_distrib,sub_div,mul_sub,neg_mul] at ht
  linarith only [ha,ht]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.mean_bound124
