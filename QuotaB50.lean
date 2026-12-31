module
public import SelectorGraph50

@[expose] public section

/-! A typical colour has n/q users. In the window this is much
larger than the threshold for short users. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Frame45 Independent44 Rare44 Redraw48
open AtomBudget50 Long50 Incoming50 ObserveU50
open SparseS50 SelectS50 PredictS50 Roots50 Usage50
open Draw44 (expect)
namespace QuotaB50
set_option maxHeartbeats 2000000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {x y : V} {ℓ K R P T W : ℝ}

def mean (V C : Type*) [Fintype V] [Fintype C] := (Fintype.card V:ℝ) / Fintype.card C

lemma palette (H : Frame G L ℓ K) : (Fintype.card C:ℝ) ≤ exp ℓ := by
  have hp := H.pos
  have hk := H.hK
  have hpK : 0 < K := by linarith
  have hB : 1 ≤ 3 * B := by unfold B; linarith [Real.add_one_le_exp 400]
  have hK : K ≤ ℓ := by
    have h : K ≤ 3*B*K := le_mul_of_one_le_left hpK.le hB
    linarith only [H.size, hk, pow_le_pow_left₀ hpK.le h 2, le_self_pow₀ hk (by decide : 2 ≠ 0)]
  have hq : 0 < (Fintype.card C:ℝ) := Nat.cast_pos.mpr H.hq
  by_contra! h
  have he : exp (Frame45.ratio (Fintype.card C) ℓ) ≤ 3 := by
    refine le_trans (b:=exp 1) (exp_le_exp.mpr ?_) (by linarith [Real.exp_one_lt_d9])
    exact (div_le_one hq).mpr h.le
  have hw := H.win
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at hw
  have h' : K*ℓ * exp (Frame45.ratio (Fintype.card C) ℓ) ≤ ℓ*ℓ*3 := by gcongr
  linarith only [h,hw,h',MarginU50.power H.min (by decide : 2 ≤ 100),sq_nonneg ℓ]

lemma quota (H : Frame G L ℓ K) (hn : exp ℓ ^ 6 ≤ Fintype.card V) :
    0 < beta V ℓ ∧ 1 ≤ beta V ℓ ∧ 1024 * beta V ℓ ≤ mean V C := by
  have hp := H.pos
  have h1 : 1 ≤ ℓ := by linarith [H.min]
  have h2 := Real.one_le_exp_iff.mpr hp.le
  have hn' : 0 < (Fintype.card V:ℝ) := lt_of_lt_of_le (by positivity) hn
  have hq : 0 < (Fintype.card C:ℝ) := Nat.cast_pos.mpr H.hq
  refine ⟨(MarginS50.values H.min hn).1,?_,?_⟩
  · rw [beta,le_div_iff₀ (by positivity),one_mul]
    have hd := (pow_le_pow_right₀ h1 (by decide : 4 ≤ 1024)).trans (Spread50.growth H.min)
    exact (mul_le_mul_of_nonneg_left hd (exp_pos ℓ).le).trans
      ((pow_two _).symm.trans_le ((pow_le_pow_right₀ h2 (by decide : 2 ≤ 6)).trans hn))
  refine le_trans ?_ (div_le_div_of_nonneg_left hn'.le hq (palette H))
  unfold beta
  field_simp
  linarith only [H.min,le_self_pow₀ h1 (by decide : 4 ≠ 0)]

lemma identity (V C : Type*) [Fintype V] [Fintype C] (hq : 0 < Fintype.card C) :
    (Fintype.card C:ℝ) * mean V C = Fintype.card V :=
  mul_div_cancel₀ _ (Nat.cast_pos.mpr hq).ne'

end QuotaB50
#print axioms QuotaB50.palette
#print axioms QuotaB50.quota
