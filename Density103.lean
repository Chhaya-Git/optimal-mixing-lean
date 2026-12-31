module
public import AppliedM50

@[expose] public section

/-! The same integer density threshold applies on the larger fraction
1/(d ℓ¹⁰). The base in the geometric bound still fits under 1/ℓ,
and the prefactor only decreases. Adapted from DensityM50,
ChoicesM50 and AppliedM50. -/
noncomputable section
open scoped Classical
open Finset Real PaperB EnsembleY50 ScopeH50 SparseM50
open ChoicesM50 (threshold)
open DensityM50 (logarithm)
namespace Density103
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {G : Network V} {d n m h j : ℕ} {ℓ : ℝ}

def fraction (d : ℕ) (ℓ : ℝ) := 1/((d:ℝ)*ℓ^10)

variable (H : Data n d ℓ)
include H

lemma fraction_le : DensityM50.fraction d ℓ ≤ fraction d ℓ := by
  have hp := H.hℓ
  have hd := H.hd
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (by linarith only [H.hl] : 1 ≤ ℓ) (by decide : 10 ≤ 13)) hd.le)

lemma exponent (hj : 2*ℓ ≤ (j:ℝ)*log ℓ) :
    exp 1 / fraction d ℓ * (1/ℓ)^j ≤ 1/2 := by
  have hp := H.hℓ
  have hd := H.hd
  exact le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left
    (exp_pos _).le (by unfold DensityM50.fraction; positivity) (fraction_le H))
    (by positivity)) (DensityM50.exponent H hj)

lemma upper (hj : 2 ≤ j) :
    2*exp 1*d*fraction d ℓ/j ≤ 1/ℓ := by
  have hd := H.hd
  have hp := H.hℓ
  have hj' : 2 ≤ (j:ℝ) := by exact_mod_cast hj
  have hj₀ : 0 < (j:ℝ) := by linarith
  unfold fraction
  field_simp
  have ht := le_self_pow₀ (by linarith [H.hl] : 1 ≤ ℓ) (by decide : 9 ≠ 0)
  linarith only [ht,H.hl,exp_one_lt_d9,mul_le_mul_of_nonneg_right hj' (by positivity : 0 ≤ ℓ^9)]

lemma fit (hj : (j:ℝ) ≤ ℓ^2) : 4*(j:ℝ)*fraction d ℓ ≤ d := by
  have hd := H.hd
  have hp := H.hℓ
  unfold fraction
  field_simp
  have ht := pow_le_pow_right₀ (by linarith [H.hl] : 1 ≤ ℓ) (by decide : 2 ≤ 10)
  have he : 4 ≤ (d:ℝ)^2 := by nlinarith [H.high,H.hl]
  linarith only [ht,hj,mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ ℓ^10)]

theorem params_of (hj : 2*ℓ ≤ (j:ℝ)*log ℓ) (hm : (j:ℝ) ≤ ℓ^2) :
    Params d j (fraction d ℓ) := by
  have hp := H.hℓ
  have hd := H.hd
  have h : 2 ≤ j := by
    by_contra! hu
    have hh : (j:ℝ) < 2 := by exact_mod_cast hu
    linarith only [hj,(logarithm H).2,H.hℓ,
      mul_lt_mul_of_pos_right hh (by linarith [(logarithm H).1] : 0 < log ℓ)]
  refine ⟨by unfold fraction; positivity,h,fit H hm,?_⟩
  exact le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by unfold fraction; positivity) (upper H h) j)
    (by unfold fraction; positivity)) (exponent H hj)

lemma params : Params d (threshold ℓ) (fraction d ℓ) := by
  have hp := H.hℓ
  have hu : 0 < log ℓ := by linarith [(logarithm H).1]
  refine params_of H ((div_le_iff₀ hu).mp (Nat.le_ceil _)) ?_
  have hd : 2*ℓ/log ℓ ≤ 2*ℓ := div_le_self (by positivity) (logarithm H).1
  have hs : (threshold ℓ:ℝ) < 2*ℓ/log ℓ + 1 := Nat.ceil_lt_add_one (by positivity)
  nlinarith [H.hl]

lemma pins (hs : (m:ℝ) ≤ (n:ℝ)*fraction d ℓ) :
    ℓ*(1+exp ℓ)*((m:ℝ)+1) ≤ n := by
  have hp := H.hℓ
  have hd := H.hd
  have hn := H.hn
  have hl : 4*ℓ ≤ (d:ℝ) := by
    linarith only [H.large,le_self_pow₀ (by linarith [H.hl] : 1 ≤ ℓ) (by decide : 4 ≠ 0),hp]
  have ha : 2*ℓ*d ≤ (n:ℝ)/2 := by
    linarith only [H.graph,mul_le_mul_of_nonneg_right hl hd.le]
  have hb : 2*ℓ*d*((n:ℝ)*fraction d ℓ) ≤ (n:ℝ)/2 := by
    unfold fraction
    field_simp
    linarith [le_self_pow₀ (by linarith [H.hl] : 1 ≤ ℓ) (by decide : 9 ≠ 0),H.hl]
  rw [H.log]
  have ht : ℓ*(1+(d:ℝ)) ≤ 2*ℓ*d := by
    nlinarith [H.high,H.hl]
  refine le_trans (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (m:ℝ)+1)) ?_
  linarith only [ha,hb,mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*ℓ*d)]

omit H in
theorem sharp (H : Data (Fintype.card V) d ℓ) :
    uniform d (fun G : Network V =>
      ¬small (2*threshold ℓ) (fraction d ℓ) G) ≤ 2*d*ℓ^10/Fintype.card V := by
  refine (SparseM50.probability (Nat.cast_pos.mp H.hd) (TinyM50.order H)
    (params H) le_rfl).trans_eq ?_
  unfold fraction
  have hd := H.hd
  have hp := H.hℓ
  have hn := H.hn
  field_simp

omit H in
theorem probability (H : Data (Fintype.card V) d ℓ) :
    uniform d (fun G : Network V =>
      ¬small (2*threshold ℓ) (fraction d ℓ) G) ≤ 2*d*ℓ^13/Fintype.card V :=
  (sharp H).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (show 1 ≤ ℓ by linarith only [H.hl]) (by decide : 10 ≤ 13))
      (by positivity)) H.hn.le)

omit H in
theorem transfer {J : ℕ} (hu : small (2*threshold ℓ) (fraction d ℓ) G)
    (hs : (↑(4*m*(J-1):ℕ):ℝ) ≤ (Fintype.card V:ℝ)*fraction d ℓ)
    (hh : 2*threshold ℓ ≤ h) (A : Finset V)
    (hA : A.card ≤ 4*m*(J-1)) (hn : A.Nonempty) :
    G.incid A < h*A.card :=
  lt_of_lt_of_le (hu A ((Nat.cast_le.mpr hA).trans hs) hn) (Nat.mul_le_mul_right _ hh)

end Density103
#print axioms Density103.params
#print axioms Density103.pins
#print axioms Density103.sharp
#print axioms Density103.probability
#print axioms Density103.transfer
