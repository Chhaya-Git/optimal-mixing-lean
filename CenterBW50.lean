module
public import SpikesBV50
public import Imbalance50Replay

@[expose] public section

/-! The weighted test controls the error in centring on the exterior. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TiltBO50 DrawO50 SlotsBF50 EnsembleY50 RangeF50
namespace CenterBW50
set_option maxHeartbeats 1800000
variable {V I : Type*} [Fintype V] [Fintype I] {G : Network V}
    {f g : V → ℝ} {p a b : I → ℝ} {X Y S T : Finset V}
    {n d m k q : ℕ} {ℓ r D A B L z : ℝ} {x w t σ : ℝ} {i j : ℤ}

open SpikesBV50 TallBU50 BudgetBV50

lemma mark_size (f : V → ℝ) : ∑ x, TallBU50.mark f x = ((zeros f)ᶜ.card:ℝ) := by
  have hw : (zeros f)ᶜ = univ.filter (fun x => f x ≠ 0) := by ext; simp [zeros]
  rw [hw,← sum_boole]
  exact sum_congr rfl fun x _ => by unfold TallBU50.mark;split <;>simp [*]

lemma large (H : Range n d q ℓ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ d ∧ cap d ℓ ≤ k ∧ (k:ℝ) ≤ 2*cap d ℓ ∧ √(d:ℝ) ≤ k := by
  have hd := H.data.hd
  have hl : 1 ≤ ℓ := by linarith [H.data.hl]
  have hh : ℓ^12 ≤ √(d:ℝ) := by
    have he : 10^6*ℓ^24 ≤ d := H.data.log ▸ MarginU50.power H.data.min (by decide : 24 ≤ 100)
    rw [Real.le_sqrt (by positivity) (by positivity),← pow_mul,show 12*2=24 by decide]
    linarith only [he,hd]
  have he : √(d:ℝ) ≤ cap d ℓ := le_mul_of_one_le_right (sqrt_nonneg _) (one_le_pow₀ hl)
  have hm : 1 ≤ cap d ℓ := (one_le_pow₀ hl).trans (hh.trans he)
  refine ⟨⌈cap d ℓ⌉₊,Nat.ceil_pos.mpr (by linarith),Nat.ceil_le.mpr ?_,Nat.le_ceil _,?_,
    he.trans (Nat.le_ceil _)⟩
  · exact (mul_le_mul_of_nonneg_left hh (sqrt_nonneg _)).trans_eq
      (by rw [← pow_two,Real.sq_sqrt hd.le])
  linarith only [hm,Nat.ceil_lt_add_one (by linarith : 0 ≤ cap d ℓ)]

lemma margin {n s d k : ℝ} (hn : 0 < n) (hd : 0 < d) (hs : 0 ≤ s)
    (hl : 10^36 ≤ ℓ) (hx : ℓ^48*s ≤ 1024*n) (hk : √d ≤ k)
    (hu : k ≤ 2*(√d*ℓ^12)) (he : x ≤ 1024*n) :
    ℓ^6*ScalarBO50.cost ℓ (d/n) k s (2*x) (s+s) ≤ √d*n := by
  have hp : 0 < k := lt_of_lt_of_le (sqrt_pos.mpr hd) hk
  have hl' : 1 ≤ ℓ := by linarith
  have he' : d/n/k*s*(2*x) ≤ 2048*√d*s := by
    have hb := mul_le_mul_of_nonneg_right hk (sqrt_nonneg d)
    rw [← pow_two,Real.sq_sqrt hd.le] at hb
    rcases hs.eq_or_lt with hs|hs
    · rw [← hs];ring_nf;exact le_rfl
    field_simp
    linarith only [mul_le_mul_of_nonneg_right he hd.le,mul_le_mul_of_nonneg_right hb hn.le]
  have hm : 4096*1024*ℓ^19 ≤ ℓ^48 := by
    linarith only [mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ ℓ^19),
      pow_le_pow_right₀ hl' (by decide : 20 ≤ 48),show 0 ≤ ℓ^19 by positivity]
  unfold ScalarBO50.cost
  linarith only [mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ ℓ^6),
    mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ ℓ^7*s),
    mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ √d*s),
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hl' (by decide : 6 ≤ 19))
      (by positivity : 0 ≤ √d*s),mul_le_mul_of_nonneg_left hx (sqrt_nonneg d)]

end CenterBW50
#print axioms CenterBW50.margin
