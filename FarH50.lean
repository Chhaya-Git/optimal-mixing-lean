module
public import BandH50

@[expose] public section

/-! The upper threshold for a large colour class. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 EnsembleY50 AvoidZ50
namespace FarH50
set_option maxHeartbeats 1700000
variable {V I : Type*} [Fintype V] {G : Network V} {A B : Finset V}
  {d n q m : ℕ} {ℓ p r u t x y W T R K : ℝ}

open ScopeH50 BandH50 AvoidH50
variable (D : Band n d q ℓ K R W T)
include D

lemma entropy :
    n*exp (-((1+W)*ratio d q-2-10240*R)) ≤
      10240*R*(1/(1024*R))/2*size n d ℓ := by
  have he : -((1+W)*ratio d q-2-10240*R) ≤ -ratio d q-log K := by
    linarith only [D.far]
  have ht := mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) D.data.hn.le
  rw [exp_sub,exp_log D.hK,← mul_div_assoc] at ht
  refine ht.trans ((div_le_iff₀ D.hK).mpr ?_)
  rw [show 10240*R*(1/(1024*R))/2 = 5 by have := D.hR; field_simp; ring]
  linarith only [D.price,mul_nonneg D.hK.le (show 0 ≤ size n d ℓ by linarith [D.data.size_one])]

theorem params :
    Params n d ℓ ((1+W)*avg n q) ((1+W)*ratio d q) (1/(1024*R)) (10240*R) := by
  have hR := D.hR
  refine ⟨mul_nonneg (by linarith [D.wr]) D.pos.le,D.max,D.mean _,by positivity,?_,
    by positivity,?_,entropy D⟩
  · refine le_trans ((div_le_one (by positivity : 0 < 1024*R)).mpr
      (by linarith [D.positive])) (by linarith [D.data.hl])
  field_simp
  norm_num

lemma bound :
    ((1+W)*avg n q+1+1/(1024*R)*size n d ℓ)*(R/ℓ) ≤ avg n q/128 := by
  have hp := mul_le_mul_of_nonneg_left (show (1+W)*avg n q+1 ≤ 3*scale n d ℓ by
    linarith only [D.max,D.data.scale_one]) D.hR.le
  have ht := mul_le_mul_of_nonneg_right D.large (show 0 ≤ scale n d ℓ by
    linarith [D.data.scale_one])
  have hu := mul_le_mul_of_nonneg_right D.below D.data.hℓ.le
  have hR := D.hR
  have hl := D.data.hℓ
  unfold size
  field_simp
  linarith only [hp,ht,hu]

end FarH50
#print axioms FarH50.params
#print axioms FarH50.bound
