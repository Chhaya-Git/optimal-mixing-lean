module
public import FarH50

@[expose] public section

/-! The lower threshold ensuring many modest lists. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 EnsembleY50 AvoidZ50
namespace NearH50
set_option maxHeartbeats 1700000
variable {V I : Type*} [Fintype V] {G : Network V} {A B : Finset V}
  {d n q m : ℕ} {ℓ p r u t x y W T R K : ℝ}

open ScopeH50 BandH50 AvoidH50
variable (D : Band n d q ℓ K R W T)
include D

lemma entropy :
    n*exp (-((1-3*W)*ratio d q-2-1)) ≤
      1*(T/4096)/2*size n d ℓ := by
  rw [show -((1-3*W)*ratio d q-2-1) =
    -ratio d q+(3*W*ratio d q+3) by ring,exp_add,← mul_assoc]
  have ht := mul_le_mul_of_nonneg_right D.price (exp_pos (3*W*ratio d q+3)).le
  have he := mul_le_mul_of_nonneg_right D.near
    (show 0 ≤ size n d ℓ by linarith [D.data.size_one])
  linarith only [ht,he]

theorem params :
    Params n d ℓ ((1-3*W)*avg n q) ((1-3*W)*ratio d q) (T/4096) 1 := by
  refine ⟨mul_nonneg (by linarith [D.wn]) D.pos.le,D.modest,D.mean _,
    by linarith [D.big],by linarith [D.narrow,D.data.hl],zero_le_one,
    by linarith [D.big],entropy D⟩

lemma bound :
    ((1-3*W)*avg n q+1+(T/4096)*size n d ℓ)*(1/(T*ℓ)) ≤ avg n q/512 := by
  have hp : (1-3*W)*avg n q+1 ≤ 3*size n d ℓ := by
    linarith only [D.modest,D.data.small,D.data.size_one]
  have ht := mul_le_mul_of_nonneg_right D.big (show 0 ≤ size n d ℓ by
    linarith [D.data.size_one])
  have hu := mul_le_mul_of_nonneg_right D.below (mul_nonneg D.data.hℓ.le D.hT.le)
  have hT := D.hT
  have hl := D.data.hℓ
  field_simp
  unfold size at *
  linarith only [hp,ht,hu,D.data.scale_one,show 0 ≤ scale n d ℓ * ℓ from
    mul_nonneg (by linarith [D.data.scale_one]) hl.le]

end NearH50
#print axioms NearH50.params
#print axioms NearH50.bound
