module
public import Thin98

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Clear97
open Finset Redraw93 Real CutsC50
set_option maxHeartbeats 1300000
variable {V C : Type*} {G : Network V} {A : V → Finset C} {s : V → C}
    {blank b : C} {S D : Finset V} {d k : ℕ} {ℓ c : ℝ}

variable [Fintype V] [DecidableEq C]

/-- On the cut event a small exceptional set together with any number
of users of one colour has all its nonempty subgraphs of average degree
strictly less than the candidate count. -/
theorem density98 (hr : ∀ x, (G.nb x).card = d) (hd : 0 < (d:ℝ))
    (ht : thin98 d ℓ (c/64) G) (hbig : 4096 ≤ c*ℓ) (hk : c*ℓ/8 ≤ k)
    (hs : Admissible G blank A s) (hlive : ∀ x ∈ S, s x ≠ blank) (b : C)
    (U : Finset V) (hu : U ⊆ S) (hne : U.Nonempty)
    (hsmall : ((U \ users S s b).card:ℝ) ≤ Fintype.card V/(d:ℝ)) :
    ∑ x ∈ U, (G.nb x ∩ U).card < k*U.card := by
  by_cases hm : (U.card:ℝ) ≤ Fintype.card V*(1/(d:ℝ)^3)
  · have hk' : (4:ℝ) ≤ k := by linarith only [hbig,hk]
    exact lt_of_lt_of_le (ht.1 U hm hne) (Nat.mul_le_mul_right _ (by exact_mod_cast hk'))
  let X := U \ users S s b
  have hx : X.card ≤ U.card := card_le_card sdiff_subset
  have hu' : 0 < (U.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hne)
  have hku := mul_le_mul_of_nonneg_right hk hu'.le
  have hbu := mul_le_mul_of_nonneg_right hbig hu'.le
  change G.incid U < k*U.card
  apply (Nat.cast_lt (α:=ℝ)).mp
  rw [Nat.cast_mul]
  refine lt_of_le_of_lt (cover98 hs hlive U hu b) ?_
  change 2*edges G X U < _
  by_cases hsiz : 64*(X.card+U.card) ≤ Fintype.card V
  · have hlow : (Fintype.card V:ℝ)/(d:ℝ)^3 ≤ X.card+(U.card:ℝ) := by
      rw [mul_one_div] at hm
      linarith only [hm,Nat.cast_nonneg (α:=ℝ) X.card]
    have hcut := ht.2 X U hsiz hlow hsmall
    have hxu := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hx)
      (show 0 ≤ c*ℓ by linarith only [hbig])
    linarith only [hxu,hcut,hku,hbu,hu']
  have hhi : (Fintype.card V:ℝ) < 128*(U.card:ℝ) := by
    exact_mod_cast (show Fintype.card V < 128*U.card by omega)
  have hbound : edges G X U ≤ Fintype.card V :=
    (crude98 hr X U).trans ((le_div_iff₀ hd).mp hsmall)
  linarith only [hhi,hbound,hku,hbu,hu']

end PaperB.Clear97
#print axioms PaperB.Clear97.density98
