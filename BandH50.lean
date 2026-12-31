module
public import NonneighborsH50

@[expose] public section

/-! Uniform numerical conditions for the two independent-set
estimates. Their slack and list-length constants are explicit. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 EnsembleY50 AvoidZ50
namespace BandH50
set_option maxHeartbeats 1700000
variable {V I : Type*} [Fintype V] {G : Network V} {A B : Finset V}
  {d n q m : ℕ} {ℓ p r u t x y W T R K : ℝ}

open ScopeH50

def avg (n q : ℕ) := (n:ℝ)/q
def ratio (d q : ℕ) := (d:ℝ)/q

structure Band (n d q : ℕ) (ℓ K R W T : ℝ) : Prop where
  data : Data n d ℓ
  colors : 0 < q
  min : 1 ≤ K
  lower : ℓ/2 ≤ ratio d q
  upper : ratio d q ≤ ℓ
  window : q*exp (-ratio d q) ≤ K*ℓ
  wr : 0 ≤ W
  wn : W ≤ 1/16
  positive : 1 ≤ R
  large : 1024*R ≤ ℓ
  far : log K + 2 + 10240*R ≤ W*ratio d q
  near : 8192*K*exp (3*W*ratio d q+3) ≤ T
  big : 40960 ≤ T
  narrow : T ≤ ℓ

namespace Band
variable (D : Band n d q ℓ K R W T)
include D

lemma hq : 0 < (q:ℝ) := Nat.cast_pos.mpr D.colors
lemma hK : 0 < K := by linarith [D.min]
lemma hR : 0 < R := by linarith [D.positive]
lemma hT : 0 < T := by linarith [D.big]
lemma pos : 0 < avg n q := div_pos D.data.hn D.hq

lemma below : scale n d ℓ/2 ≤ avg n q := by
  have he := (le_div_iff₀ D.hq).mp D.lower
  have hd := D.data.hd
  have hq := D.hq
  have hn := D.data.hn
  unfold avg scale
  field_simp
  linarith only [he]

lemma above : avg n q ≤ scale n d ℓ := by
  have he := (div_le_iff₀ D.hq).mp D.upper
  have hd := D.data.hd
  have hq := D.hq
  have hn := D.data.hn
  unfold avg scale
  field_simp
  linarith only [he]

lemma mean (x : ℝ) : (d:ℝ)/n * (x*avg n q) = x*ratio d q := by
  have hn := D.data.hn
  unfold avg ratio
  field_simp

lemma price : n*exp (-ratio d q) ≤ K*size n d ℓ := by
  have he := mul_le_mul_of_nonneg_left D.window D.pos.le
  have ht := mul_le_mul_of_nonneg_right D.above (mul_nonneg D.hK.le D.data.hℓ.le)
  have h₁ : avg n q * (q:ℝ) = n := div_mul_cancel₀ _ D.hq.ne'
  rw [← mul_assoc,h₁] at he
  unfold size
  linarith only [he,ht]

lemma max : (1+W)*avg n q ≤ 2*scale n d ℓ := by
  linarith only [D.above,mul_le_mul_of_nonneg_right D.wn D.pos.le,D.pos]
lemma modest : (1-3*W)*avg n q ≤ 2*scale n d ℓ := by
  linarith only [D.above,mul_nonneg D.wr D.pos.le,D.pos]

end Band
end BandH50
#print axioms BandH50.Band.below
#print axioms BandH50.Band.price
