module
public import TotalsBU50

@[expose] public section

/-! Estimates for the upper part of the vector and the overlap with the bounded part. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TiltBO50 ScalarBO50 BandsBR50 ActivateBR50 ScopeH50
namespace HighBU50
set_option maxHeartbeats 1800000
variable {V : Type*} [Fintype V] {G : Network V}
    {a b p f g y u : V → ℝ} {X Y S T : Finset V}
    {n d m k q : ℕ} {ℓ r D A B L z : ℝ} {x w : V} {σ : ℝ} {i j : ℤ}

open TallBU50 HeightBU50 NearBR50

variable (H : Data (Fintype.card V) d ℓ) (W : Tall u ℓ) (hb : CodeBP50.event d ℓ G)
include H W hb

lemma near_bound (h : Height d k ℓ) :
    |∑ x, ∑ w, near G (d/(Fintype.card V:ℝ)) k (mark u) u x w| ≤
      √(d:ℝ)/10000 * energy u := by
  have hk : 1 ≤ k := by have := h.large;omega
  have he := NearBU50.bound (hb k hk h.top) hk H.hℓ.le (fun x => (mark_bounds u x).1)
    (fun x => (mark_bounds u x).2) (sparse H W) u
  rw [mark_total] at he
  exact he.trans (mul_le_mul_of_nonneg_right (reserve H h) (PolarBS50.nonnegative _))

theorem high (hc : ImbalanceBT50.cuts d ℓ G) (hr : ∀ x, (G.nb x).card=d) :
    |form G (d/(Fintype.card V:ℝ)) u u| ≤ 348/100*√(d:ℝ)*energy u := by
  obtain ⟨k,h⟩ := HeightBU50.choose H
  have ht := SumBR50.triangle G (d/(Fintype.card V:ℝ)) (mark u) u
  simp only [mark_entry] at ht
  rw [← abs_neg,← ht,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have he := TotalsBU50.bound H h W hc hr
  have hn := near_bound H W hb h
  have hl : 0 ≤ √(d:ℝ)*energy u := mul_nonneg (sqrt_nonneg _) (PolarBS50.nonnegative _)
  dsimp only at he
  linarith only [he,hn,hl,abs_sub_abs_le_abs_sub
    (∑ x, ∑ w, charge G (d/(Fintype.card V:ℝ)) (mark u) u x w)
    (∑ x, ∑ w, near G (d/(Fintype.card V:ℝ)) k (mark u) u x w)]

theorem overlap (ha : ∀ x, |u x| ≤ ℓ^24) :
    |form G (d/(Fintype.card V:ℝ)) u u| ≤ √(d:ℝ)/5000*energy u := by
  obtain ⟨k,h⟩ := HeightBU50.choose H
  have ht := SumBR50.triangle G (d/(Fintype.card V:ℝ)) (mark u) u
  have he (r : ℝ) (x w : V) :
      near G r k (mark u) u x w = charge G r (mark u) u x w := by
    by_cases hx : u x=0
    · simp [near,charge,hx]
    have hl : 1 ≤ scale (BandsBR50.row u x) := by
      have hu : |u x| ≤ 2*scale (BandsBR50.row u x) := BandsBR50.high _
      linarith only [hu,W.lower x hx,H.hl,le_self_pow₀
        (by linarith [H.hl] : 1 ≤ ℓ) (by decide : 6≠0)]
    exact ite_eq_left ((ha w).trans (h.min.trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) hl)))
  have hn := near_bound H W hb h
  simp only [he] at hn
  simp only [mark_entry] at ht
  rw [← abs_neg,← ht,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  linarith only [hn]

end HighBU50
#print axioms HighBU50.high
#print axioms HighBU50.overlap
