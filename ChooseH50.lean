module
public import CoverH50

@[expose] public section

/-! A concrete choice of the independent-set thresholds.
The required size of ℓ is explicit in K and R. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 EnsembleY50 AvoidZ50
namespace ChooseH50
set_option maxHeartbeats 1700000
variable {V I : Type*} [Fintype V] {G : Network V} {A B : Finset V}
  {d n q m : ℕ} {ℓ p r u t x y W T R K : ℝ}

open BandH50 ScopeH50

def gap (K R : ℝ) := log K + 2 + 10240*R

def slack (ℓ K R : ℝ) := 2*gap K R/ℓ

def cap (K R : ℝ) := 40960*K*exp (6*gap K R+3)

variable (hK : 1 ≤ K) (hR : 1 ≤ R)
include hK hR

omit hR in
lemma high : 10240*R ≤ gap K R := by
  unfold gap
  linarith [Real.log_nonneg hK]

lemma size : 32*gap K R ≤ cap K R ∧ 40960 ≤ cap K R := by
  have h : 1 ≤ gap K R := by linarith [high (R:=R) hK]
  unfold cap
  have ht := mul_le_mul (show (40960:ℝ) ≤ 40960*K by linarith)
    (Real.add_one_le_exp (6*gap K R+3)) (by linarith) (by linarith)
  constructor <;> linarith only [ht,h]

theorem band (D : Data n d ℓ) (hq : 0 < q)
    (hl : ℓ/2 ≤ ratio d q) (hu : ratio d q ≤ ℓ)
    (hw : q*exp (-ratio d q) ≤ K*ℓ) (hc : cap K R ≤ ℓ) :
    Band n d q ℓ K R (slack ℓ K R) (cap K R) ∧ 1/ℓ ≤ slack ℓ K R := by
  obtain ⟨he,hb⟩ := size hK hR
  have hp : 1 ≤ gap K R := by linarith [high (R:=R) hK]
  have hs : 0 ≤ slack ℓ K R := div_nonneg (by linarith) D.hℓ.le
  have hm : slack ℓ K R*ℓ = 2*gap K R := div_mul_cancel₀ _ D.hℓ.ne'
  refine ⟨⟨D,hq,hK,hl,hu,hw,hs,?_,hR,?_,?_,?_,hb,hc⟩,?_⟩
  · rw [slack,div_le_iff₀ D.hℓ]
    linarith
  · linarith [high (R:=R) hK]
  · change gap K R ≤ _
    linarith only [hm,mul_le_mul_of_nonneg_left hl hs]
  · unfold cap
    apply mul_le_mul (by linarith) _ (exp_pos _).le (by linarith)
    exact exp_le_exp.mpr (by linarith only [hm,mul_le_mul_of_nonneg_left hu hs])
  rw [slack,div_le_div_iff_of_pos_right D.hℓ]
  linarith

end ChooseH50
#print axioms ChooseH50.band
