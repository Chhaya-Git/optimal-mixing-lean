module
public import Inputs112
public import ScalarBase112

@[expose] public section

/-! Adding N draws after dropping up to eight requirements costs at
most 1 + 10^5 ℓ²/q. A single omitted requirement can therefore be
restored with multiplicative cost K112. -/
noncomputable section
namespace PaperB.Overlap107
open Real
set_option maxHeartbeats 1600000
namespace Scale
variable {q D d N : ℕ} {ℓ r : ℝ} (H : Scale D q ℓ r)
include H

theorem k_ge112 : 1 ≤ K112 q ℓ := by
  have hl : 0 ≤ ℓ := by linarith only [H.lp]
  exact le_add_of_nonneg_right (by positivity)

theorem k_pow112 (hn' : (N:ℝ) ≤ 129*ℓ) :
    (K112 q ℓ ^ 2)^N * (K112 q ℓ)^8 ≤ 1 + 10^5 * ℓ^2/(q:ℝ) := by
  have hk : 0 < K112 q ℓ := lt_of_lt_of_le zero_lt_one H.k_ge112
  have hq := H.qp
  have hl : 0 < ℓ := by linarith only [H.lp]
  let x := 10^5 * ℓ^2/(q:ℝ)
  have hx : 0 ≤ x := by unfold x; positivity
  have hu : x ≤ 1 := by
    unfold x
    rw [div_le_iff₀ hq]
    linarith only [H.tiny112.2,sq_nonneg ℓ,
      mul_le_mul_of_nonneg_right H.tol_bounds.2.1 hq.le]
  have hlog : x/2 ≤ log (1+x) := by
    have hh := log_le_sub_one_of_pos (inv_pos.mpr (show 0 < 1+x by positivity))
    rw [log_inv] at hh
    have hi : (1+x)⁻¹ ≤ 1-x/2 := by
      rw [inv_eq_one_div,div_le_iff₀ (by positivity)]
      linarith only [mul_nonneg hx (sub_nonneg.mpr hu)]
    linarith only [hi,hh]
  have h₁ : log (K112 q ℓ) ≤ 128*ℓ/q :=
    (log_le_sub_one_of_pos hk).trans_eq (by rw [K112,add_sub_cancel_left])
  have h₂ : 2*(N:ℝ)+8 ≤ 266*ℓ := by linarith only [hn',H.lp]
  rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow]
  push_cast
  refine le_trans ?_ hlog
  rw [show (N:ℝ)*(2*log (K112 q ℓ)) + 8*log (K112 q ℓ) =
    (2*(N:ℝ)+8)*log (K112 q ℓ) by ring]
  refine (mul_le_mul h₂ h₁ (log_nonneg H.k_ge112) (by positivity)).trans ?_
  unfold x
  field_simp
  norm_num

theorem k_growth112 (hn' : (N:ℝ) ≤ 129*ℓ) :
    (K112 q ℓ ^ 2)^N * (K112 q ℓ)^8 ≤ 1 + tol q/8 := by
  refine (H.k_pow112 hn').trans (add_le_add le_rfl ((div_le_iff₀ H.qp).mpr ?_))
  linarith only [H.tiny112.2,sq_nonneg ℓ]

/-- A common allowance for a block of up to eight lines, each of
probability at most 3/q. The form avoids dividing by the success rate. -/
theorem block_price112 (hd : d ≤ D) (hn : 128*ℓ ≤ (N:ℝ)) (hn' : (N:ℝ) ≤ 129*ℓ)
    {p : ℝ} (hp : 0 ≤ p) (h : p ≤ 24/(q:ℝ)) :
    (K112 q ℓ ^ 2)^N * (K112 q ℓ)^8 ≤
      (1+tol q/2)*(1-exp ((d:ℝ)*p - (N:ℝ)*((1-p)/2))) := by
  obtain ⟨ht,hu,_⟩ := H.tol_bounds
  have he := (H.avoid112 hd hn hp h).2
  refine (H.k_growth112 hn').trans ?_
  linarith only [he,ht,mul_le_mul_of_nonneg_right hu
    (exp_pos ((d:ℝ)*p - (N:ℝ)*((1-p)/2))).le]

theorem can_drop112 (hd : d ≤ D) (hd' : D ≤ d+4) (hn : 128*ℓ ≤ (N:ℝ))
    (hn' : (N:ℝ) ≤ 129*ℓ) {p : ℝ} (hp : 0 ≤ p)
    (hg : |((q:ℝ)-1)*p-1| ≤ tol q) :
    CanDrop112 d N (K112 q ℓ) p := by
  have hl : 0 ≤ ℓ := by linarith only [H.lp]
  have hk := H.k_ge112
  have hk' : 0 ≤ K112 q ℓ := zero_le_one.trans hk
  have hw := (H.good_mass112 hg).trans (div_le_div_of_nonneg_right
    (show (3:ℝ) ≤ 24 by norm_num) H.qp.le)
  obtain ⟨h₀,h₁⟩ := H.avoid112 hd hn hp hw
  have ht := H.tol_bounds.2.1
  have hs : 1/2 ≤ 1-exp ((d:ℝ)*p - (N:ℝ)*((1-p)/2)) :=
    by linarith only [h₁,ht]
  have hc : (K112 q ℓ ^ 2)^N * K112 q ℓ ≤ 2 := by
    refine (mul_le_mul_of_nonneg_left (le_self_pow₀ hk (by decide : (8:ℕ) ≠ 0))
      (pow_nonneg (sq_nonneg _) N)).trans ?_
    linarith only [H.k_growth112 hn',ht]
  refine ⟨by linarith only [h₀],by linarith only [hs],?_⟩
  rw [mul_comm (K112 q ℓ),mul_assoc,mul_comm (K112 q ℓ)]
  refine (mul_le_mul (H.chance_miss112 hd' hp hg) hc (by positivity)
    (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hk))
  rw [K112,add_sub_cancel_left]
  have hq := H.qp
  field_simp
  linarith only [H.lp]

end Scale
end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.k_ge112
#print axioms PaperB.Overlap107.Scale.k_pow112
#print axioms PaperB.Overlap107.Scale.k_growth112
#print axioms PaperB.Overlap107.Scale.block_price112
#print axioms PaperB.Overlap107.Scale.can_drop112
