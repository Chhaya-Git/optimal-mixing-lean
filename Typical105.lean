module
public import TypicalRows105
public import TypicalSafe105
public import Quarter105

@[expose] public section

/-! Conditional site bound allowing exceptional outputs. An exception is
paid once, outside the weighted comparison. It is never charged per centre. -/
noncomputable section
open scoped Classical
namespace High105
open Real Finset PaperB Independent44 Spectral45
set_option maxHeartbeats 1700000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
    {L : V → Finset C} {ℓ b : ℝ}
variable (H : Frame G L ℓ b) (x : V) (hn : exp ℓ ^ 6 ≤ Fintype.card V)
    (hb : bilinear G (exp ℓ)) (he : expansion G (exp ℓ))
include H hn hb he

theorem inside_typical :
    Rare44.mass (fun s => ¬exceptional G L ℓ b s ∧ region G L ℓ b x s) ≤
      2 * exp ℓ ^ 350 * exp (-(exp ℓ / ℓ^10)) * Fintype.card (LState G L) := by
  have hs := safe_near H hn hb he
  obtain ⟨R,w,hR,nn,hrow,norm,cmp⟩ := rows_except H x (exceptional G L ℓ b)
    (fun t ht => hs t ((le_of_not_gt ht).trans (le_add_of_nonneg_right (by positivity))))
    (fun z a s t hp ht => hs s ((prior H x z a s t hp).trans (add_le_add (le_of_not_gt ht) le_rfl)))
  obtain ⟨_,_,_,hβ1,hβd⟩ := WideResolve99.constants H.min
  have h := (setup H x).centre_green_rare 0 ((exp ℓ^3)⁻¹) (exp ℓ) (by positivity) hβ1 hβd
    (exp_pos _).le H.deg (fun z => (z,z)) (fun _ => rfl) (coverage H x)
    (fun s => ¬exceptional G L ℓ b s ∧ region G L ℓ b x s) x (fun _ h => h.2)
    R (fun s h => (hR s h.1).nn) (fun s h => (hR s h.1).right)
    w nn hrow (fun s _ => norm s) (centreDraw G L b x) _
    (exp_pos _).le (centre H x) (exp ℓ ^ 350) (by positivity)
    (fun z a s t hp ht => cmp z a s t hp ht.1)
  simpa only [range_zero,sum_empty,mul_zero,add_zero,mul_one] using h

theorem typical_quarter (ht : typical G L ℓ b) :
    4 * Rare44.mass (fun s : LState G L => Frame45.short L b s x) ≤
      Fintype.card (LState G L) := by
  refine Rare44.quarter_of_cover _ (exceptional G L ℓ b) _ _ ?_ (1/8) _ _
    ht (terminal_mass H x) (inside_typical H x hn hb he) ?_
  · intro s hs
    by_cases h : exceptional G L ℓ b s
    · exact Or.inl h
    by_cases hr : region G L ℓ b x s
    · exact Or.inr (Or.inr ⟨h,hr⟩)
    · exact Or.inr (Or.inl ⟨hs,hr⟩)
  · have h₁ : exp (-b/10^6) ≤ Terminal45.price ℓ := by
      unfold Terminal45.price
      exact (exp_le_exp.mpr (by linarith only [H.min,H.scale])).trans
        (le_add_of_nonneg_right (by positivity))
    have h₂ : 2 * exp ℓ^350 * exp (-(exp ℓ/ℓ^10)) ≤ Centre45.price ℓ (exp ℓ^350) := by
      unfold Centre45.price
      exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
    exact (add_le_add (add_le_add le_rfl h₁) h₂).trans
      (Budget45.ok H.min (by positivity) le_rfl le_rfl)

end High105
#print axioms High105.inside_typical
#print axioms High105.typical_quarter
