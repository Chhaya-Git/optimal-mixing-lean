module
public import Defs144

@[expose] public section

/-! Counting legal places for one colour by the number of vertices which avoid it. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1800000
variable {V : Type} [Fintype V] {G : Network V} {q d : ℕ} {ℓ A F : ℝ}

theorem volume144 (D : ScopeH50.Data (Fintype.card V) d ℓ) (ha : 0 ≤ A)
    (_ht : ℓ/2 ≤ ℓ - 2*log ℓ - A - 1) (_hq : 0 < q)
    (hr : ℓ - 2*log ℓ - A ≤ (d:ℝ)/q)
    (h : AvoidH50.Good G ((ℓ - 2*log ℓ - A - 1)*Fintype.card V/d)
      (F * ScopeH50.size (Fintype.card V) d ℓ)) :
    cover144 G d q ((2+F)*ScopeH50.size (Fintype.card V) d ℓ) := by
  intro I _ hi
  have ht : (ℓ - 2*log ℓ - A - 1)*Fintype.card V/d ≤ (I.card:ℝ) :=
    (div_le_iff₀' D.hd).mpr ((mul_le_mul_of_nonneg_right
      (show ℓ - 2*log ℓ - A - 1 ≤ (d:ℝ)/q - 1 by linarith only [hr]) D.hn.le).trans hi)
  have hx : ((extra144 G I).card:ℝ) ≤ Rare44.mass (CoverB50.avoid G I) := by
    rw [Rare44.mass_eq_card]
    apply Nat.cast_le.mpr
    exact card_le_card fun v hv => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2.2⟩
  have hu : (ℓ - 2*log ℓ - A - 1)*Fintype.card V/d ≤ ScopeH50.scale (Fintype.card V) d ℓ := by
    rw [ScopeH50.scale,mul_comm (Fintype.card V:ℝ)]
    apply div_le_div_of_nonneg_right _ D.hd.le
    apply mul_le_mul_of_nonneg_right _ D.hn.le
    linarith only [ha,log_nonneg (show 1 ≤ ℓ by linarith only [D.hl])]
  refine (hx.trans (h I ht)).trans ?_
  linarith only [hu,D.small,D.size_one]

theorem budget144 (D : ScopeH50.Data (Fintype.card V) d ℓ)
    (ht : ℓ/2 ≤ ℓ - 2*log ℓ - A - 1) (hq : 0 < q)
    (hr : ℓ - 2*log ℓ - A ≤ (d:ℝ)/q) (hf : 0 ≤ F)
    (hn : 2*10^10*(d:ℝ)^2 ≤ Fintype.card V) :
    (Fintype.card V:ℝ) + q*((2+F)*ScopeH50.size (Fintype.card V) d ℓ) + 2*10^10*(d:ℝ)^2 ≤
      Fintype.card V*((6+2*F)*ℓ) := by
  have h₁ := (le_div_iff₀ (Nat.cast_pos.mpr hq : 0 < (q:ℝ))).mp hr
  have h₂ : (q:ℝ)*ℓ ≤ 2*d := by
    linarith only [h₁,mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) q),
      Nat.cast_nonneg (α:=ℝ) q]
  have hu : (q:ℝ)*ScopeH50.size (Fintype.card V) d ℓ ≤ 2*Fintype.card V*ℓ := by
    have hd := D.hd
    unfold ScopeH50.size ScopeH50.scale
    field_simp
    linarith only [mul_le_mul_of_nonneg_right h₂ (mul_nonneg D.hn.le D.hℓ.le)]
  have hb := mul_le_mul_of_nonneg_left hu (show 0 ≤ 2+F by positivity)
  linarith only [hb,hn,mul_le_mul_of_nonneg_left D.hl D.hn.le,D.hn]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.volume144
#print axioms PaperB.Overlap107.budget144
