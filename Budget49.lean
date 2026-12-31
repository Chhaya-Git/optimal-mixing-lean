module
public import Scale49

@[expose] public section

/-! Explicit absorption of the nearby and distant errors. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Frame45 Operator49 Weights49 Scale49
namespace Budget49
set_option maxHeartbeats 2200000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
    {ℓ K κ R t : ℝ} {q : ℕ}
    (s : Scale ℓ q R t)
include s

lemma tiny (n : ℕ) (hn : n ≤ 127) : 10^8 * R^n / t ≤ 1/32 := by
  rw [div_le_iff₀ s.pos]
  have h := r1 s
  have h' := mul_le_mul_of_nonneg_right s.big (show 0 ≤ R^n by positivity)
  have h₁ : R * R^n ≤ t := by
    rw [← pow_succ']
    exact (pow_le_pow_right₀ h (by omega : n+1 ≤ 128)).trans s.wide
  linarith only [h₁,h',show 0 ≤ R^n by positivity]

lemma shrink (n : ℕ) (hn : n ≤ 127) : 2 * R^n / t^2 ≤ 1/32 := by
  have hr := r1 s
  have ht := t1 s
  refine le_trans ?_ (tiny s n hn)
  have tt : t ≤ t^2 := le_self_pow₀ ht (by decide)
  gcongr
  norm_num

lemma cap_le : cap q ℓ ≤ 1 := by
  have hr := r1 s
  have ht := t1 s
  have hw : wrow ℓ 32 ≤ R^68 := W s 32 le_rfl
  have hh := Scale49.rate s
  have hl := Scale49.limit s
  have hwalk := Scale49.walk s
  have hp : 0 ≤ Centre48.limit ℓ := by unfold Centre48.limit; positivity
  have hq : 0 ≤ Graph48.rate q ℓ := by
    rw [Graph48.rate, ← mul_one_div]; exact mul_nonneg s.log_nn s.inv
  have hf : 0 ≤ walkSum ℓ := by unfold walkSum; positivity
  have hnn := wnn ℓ 32
  calc
    cap q ℓ ≤ R^4/t^2 * R^5 + 2 * (R^68 * (R^7 * (R^4/t^2))) := by
      unfold cap
      gcongr
    _ = R^9 / t^2 + 2 * R^79 / t^2 := by ring
    _ ≤ _ := by
      have h : R^9 / t^2 ≤ 1/32 :=
        (div_le_div_of_nonneg_right (le_mul_of_one_le_left (by positivity)
          (by norm_num : (1:ℝ) ≤ 2)) (sq_nonneg t)).trans (shrink s 9 (by decide))
      linarith only [h,shrink s 79 (by decide)]

lemma noise_le : noise ℓ ≤ 1/32 := by
  have hr := r1 s
  have ht := t1 s
  have hw : wrow ℓ 32 ≤ R^68 := W s 32 le_rfl
  have hl := Scale49.limit s
  have hp : 0 ≤ Centre48.limit ℓ := by unfold Centre48.limit; positivity
  have hnn := wnn ℓ 32
  have h : 0 ≤ Terminal48.b ℓ := by unfold Terminal48.b; positivity
  have hx : exp (-Terminal48.b ℓ) / Terminal48.b ℓ ≤ R^3 / t^2 :=
    (div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr h)) h).trans s.cost
  calc
    noise ℓ ≤ 2 * (R^68 * (R^7 * (R^3/t^2))) := by unfold noise; gcongr
    _ = 2 * R^78 / t^2 := by ring
    _ ≤ _ := shrink s 78 (by decide)

lemma budget_le : budget ℓ ≤ 128 * R^71 / t := by
  have hr := r1 s
  have ht := t1 s
  have hp := s.pos
  have hw : wrow ℓ 12 ≤ R^28 := W s 12 (by decide)
  have hnn := wnn ℓ 12
  have hn := Rate48.nn ℓ
  have hd := d_bound s
  have hd' := dnn ℓ
  have hρ := rho_bound s
  have he : 1 + exp ℓ ≤ 2*t^2 := by rw [s.d]; linarith [show 1 ≤ t^2 from one_le_pow₀ ht]
  calc
    budget ℓ ≤ R^28 * (R * ((2 * (R/t)^13) * (R * R^28))) * (2*t^2)^6 := by
      unfold budget
      gcongr
    _ = 128 * R^71 / t := by field_simp; ring

lemma penalty_le (hκ : 1 ≤ κ) (hk : κ ≤ R) : Distant49.penalty ℓ κ ≤ 1/32 := by
  have hr := r1 s
  have ht := t1 s
  have hpos : 0 ≤ κ := by linarith
  have hp : 0 ≤ Centre48.limit ℓ := by unfold Centre48.limit; positivity
  have hnn := bnn ℓ
  have hl := Scale49.limit s
  have hb := budget_le s
  calc
    Distant49.penalty ℓ κ ≤ 2 * R^7 * (2 * (100 * R)) * (2 * (128 * R^71 / t)) := by
      unfold Distant49.penalty Distant49.price
      gcongr
    _ = 102400 * R^79 / t := by ring
    _ ≤ 10^8 * R^79 / t :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) s.pos.le
    _ ≤ _ := tiny s 79 (by decide)

omit s
theorem bound (H : Frame G L ℓ K) (hκ : 1 ≤ κ) (hk : κ ≤ ℓ^4) :
    cap (Fintype.card C) ℓ ≤ 1 ∧ Graph49.loss κ ℓ ≤ 1/8 ∧
      Feasible49.bound (Fintype.card C) ℓ ≤ 4 * (exp ℓ)^2 := by
  have scale := of_frame H
  have hc := cap_le scale
  refine ⟨hc, ?_, ?_⟩
  · unfold Graph49.loss
    linarith only [noise_le scale,penalty_le scale hκ hk]
  · unfold Feasible49.bound
    have hd := (Resolve45.constants H.min).1
    nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg (exp ℓ))]

end Budget49
#print axioms Budget49.budget_le
#print axioms Budget49.bound
