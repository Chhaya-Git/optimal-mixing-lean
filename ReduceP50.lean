module
public import SpectralP50

@[expose] public section

/-! A violating pair has enough vertices to pay for the union bound and few enough to allow the switching estimate. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 EnsembleY50 ScopeH50 CutsC50
open GraphY50 EdgesT50
namespace ReduceP50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {G : Network V} {A B : Finset V} {D : Links V}
  {d n m : ℕ} {ℓ p a b u t : ℝ}

def fits (n d : ℕ) (ℓ a b : ℝ) :=
  64*(a+b) ≤ n ∧ size n d ℓ ≤ ℓ*(a+b)

lemma arithmetic (H : Data n d ℓ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : 0 ≤ t) (h : t < 3/4*((d:ℝ)/n)*a*b - 1024*ℓ*(a+b))
    (hs : (t-(d:ℝ)/n*a*b)^2 ≤ 100*d*a*b) :
    fits n d ℓ a b := by
  let μ := (d:ℝ)/n*a*b
  have hn := H.hn
  have hd := H.hd
  have hl := H.hℓ
  have hm : 1024*ℓ*(a+b) < μ := by
    unfold μ
    linarith only [he,h,show 0 ≤ (d:ℝ)/n*a*b by positivity]
  have hp : 0 < μ := lt_of_le_of_lt (by positivity) hm
  have hμ : (n:ℝ)*μ = d*a*b := by
    unfold μ
    field_simp
  have ht : μ/4 ≤ μ-t := by
    unfold μ
    linarith only [h,show 0 ≤ ℓ*(a+b) by positivity]
  have hm' : μ ≤ 1600*n := by
    apply le_of_mul_le_mul_right _ hp
    change (t-μ)^2 ≤ _ at hs
    linarith only [hs,hμ,pow_le_pow_left₀ (show 0 ≤ μ/4 by positivity) ht 2]
  constructor
  · linarith only [hm,hm',mul_le_mul_of_nonneg_right H.hl (add_nonneg ha hb),ha,hb]
  have hb' : 0 < b := pos_of_mul_pos_right hp (by positivity : 0 ≤ (d:ℝ)/n*a)
  have hs' : ℓ*b ≤ μ := by
    linarith only [hm,show 0 ≤ ℓ*a by positivity,show 0 ≤ ℓ*b by positivity]
  have hs'' : scale n d ℓ ≤ a := by
    rw [scale,div_le_iff₀ hd]
    apply le_of_mul_le_mul_right _ hb'
    linarith only [mul_le_mul_of_nonneg_left hs' hn.le,hμ]
  rw [size,mul_comm ℓ]
  exact mul_le_mul_of_nonneg_right (by linarith) hl.le

lemma necessary (H : Data (Fintype.card V) d ℓ) (h : Centred45.residual G d)
    (hu : SmallP50.low A B d ℓ G) :
    fits (Fintype.card V) d ℓ A.card B.card :=
  arithmetic H (by positivity) (by positivity)
    (sum_nonneg fun _ _ => Nat.cast_nonneg _) hu (SpectralP50.pairing h A B)

end ReduceP50
#print axioms ReduceP50.necessary
