module
public import FirstBF50

@[expose] public section

/-! Quadratic entropy losses on bounded overlap entries. -/
noncomputable section
open scoped Classical
open Finset Real HistBE50 ProjectBE50 ModeBE50
namespace ScalarBG50
set_option maxHeartbeats 1900000
variable {V X Y I J : Type*} [Fintype V] [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {g : V → I} {f : I → ℕ} {n d m s t k : ℕ} {ℓ z a b c : ℝ}

structure Scale (k : ℕ) (ℓ : ℝ) : Prop where
  log : 9*ℓ/10+1 ≤ Real.log (k/(8*ℓ))
  large : 8*ℓ ≤ k
  min : 1 ≤ ℓ

lemma hellinger (hz : 0 ≤ z) : (√z-1)^2 ≤ z*log z-z+1 := by
  rcases hz.eq_or_lt with rfl | hz
  · simp
  have hs : 0 < √z := by positivity
  have h := log_le_sub_one_of_pos (inv_pos.mpr hs)
  rw [log_inv,log_sqrt hz.le] at h
  have ht := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ z)
  have he : (√z)⁻¹*z = √z := by
    rw [inv_mul_eq_div,div_eq_iff hs.ne',← pow_two,sq_sqrt hz.le]
  rw [sub_mul,he] at ht
  nlinarith only [ht,sq_sqrt hz.le]

lemma tiny (H : Scale k ℓ) (hz : 0 ≤ z) (hs : z ≤ k/(8*ℓ)) :
    (9*ℓ/10)*(z-1)^2 ≤ k*(z*log z-z+1) := by
  have hl : 0 < ℓ := by linarith [H.min]
  have ht := (le_div_iff₀ (by positivity : 0 < 8*ℓ)).mp hs
  have hu : (9*ℓ/10)*(√z+1)^2 ≤ k := by
    have he : (√z+1)^2 ≤ 2*(z+1) := by nlinarith [sq_sqrt hz,sq_nonneg (√z-1)]
    linarith only [ht,H.large,mul_le_mul_of_nonneg_left he hl.le,hl]
  have he : (z-1)^2 = (√z+1)^2*(√z-1)^2 := by
    rw [← mul_pow,show (√z+1)*(√z-1) = z-1 by nlinarith [sq_sqrt hz]]
  rw [he,← mul_assoc]
  exact mul_le_mul hu (hellinger hz) (sq_nonneg _) (by positivity)

lemma big (H : Scale k ℓ) (hz : k/(8*ℓ) ≤ z) (hk : z ≤ k) :
    (9*ℓ/10)*(z-1)^2 ≤ k*(z*log z-z+1) := by
  have hl : 0 < ℓ := by linarith [H.min]
  have hp : 1 ≤ (k:ℝ)/(8*ℓ) := (one_le_div (by positivity)).mpr H.large
  have he := H.log.trans (Real.log_le_log (by linarith) hz)
  have hs : (z-1)^2 ≤ z*k := by nlinarith
  have hu : 9*ℓ/10*z ≤ z*log z-z+1 := by
    linarith only [mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ z)]
  linarith only [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) k),
    mul_le_mul_of_nonneg_left hs hl.le]

theorem scalar (H : Scale k ℓ) (hz : 0 ≤ z) (hk : z ≤ k) :
    (9*ℓ/10)*(z-1)^2 ≤ k*(z*log z-z+1) := by
  rcases le_total z (k/(8*ℓ)) with he|he
  · exact tiny H hz he
  exact big H he hk

end ScalarBG50
#print axioms ScalarBG50.scalar
