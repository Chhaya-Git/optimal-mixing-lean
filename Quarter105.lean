module
public import Root105
public import Safe105

@[expose] public section
noncomputable section
open scoped Classical
namespace High105
open Real Finset PaperB Independent44 Cutoff45 Shape45 Geometry45 Boundary44
open Rare44 (ind ind_pos ind_neg ind_nonneg)
set_option maxHeartbeats 1700000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
    {L : V → Finset C} {ℓ b : ℝ}

open Spectral45
variable (H : Frame G L ℓ b) (x : V)
include H

theorem terminal_mass :
    Rare44.mass (fun s : LState G L => Frame45.short L b s x ∧ ¬region G L ℓ b x s) ≤
      exp (-b / 10^6) * Fintype.card (LState G L) := by
  refine le_trans (Rare44.mass_mono ?_)
    (Rare44.rare_count _ _ _ (Terminal45.end_hit (G:=G) (L:=L) (ℓ:=b) x))
  exact fun s hs => ⟨hs.1,root H s x x x (fun h => hs.2 ⟨1,le_rfl,le_rfl,h⟩)⟩

/-- With a pointwise count the comparison needs no exceptional set.
Zero recursion levels leave just the one centre projection. -/
theorem inside_mass (hs : ∀ s, Test G L ℓ b s) :
    Rare44.mass (region G L ℓ b x) ≤
      2 * exp ℓ ^ 350 * exp (-(exp ℓ / ℓ^10)) * Fintype.card (LState G L) := by
  obtain ⟨R,w,hR,nn,hrow,norm,cmp⟩ := rows H x hs
  obtain ⟨_,_,_,hβ1,hβd⟩ := WideResolve99.constants H.min
  have h := (setup H x).centre_green_rare 0 ((exp ℓ^3)⁻¹) (exp ℓ) (by positivity) hβ1 hβd
    (exp_pos _).le H.deg (fun z => (z,z)) (fun _ => rfl) (coverage H x)
    (region G L ℓ b x) x (fun _ h => h) R (fun s _ => (hR s).nn) (fun s _ => (hR s).right)
    w nn hrow (fun s _ => norm s) (centreDraw G L b x) _
    (exp_pos _).le (centre H x) (exp ℓ ^ 350) (by positivity) (fun z a s t hp _ => cmp z a s t hp)
  simpa only [range_zero,sum_empty,mul_zero,add_zero,mul_one] using h

theorem one_site (hn : exp ℓ ^ 6 ≤ Fintype.card V)
    (hb : bilinear G (exp ℓ)) (he : expansion G (exp ℓ)) (hem : empirical G L ℓ b) :
    Rare44.mass (fun s : LState G L => Frame45.short L b s x) ≤
      (exp (-b / 10^6) + 2 * exp ℓ ^ 350 * exp (-(exp ℓ / ℓ^10))) *
        Fintype.card (LState G L) := by
  rw [add_mul]
  refine le_trans ?_ (add_le_add (terminal_mass H x) (inside_mass H x (safe H hn hb he hem)))
  unfold Rare44.mass
  rw [←sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  by_cases hr : region G L ℓ b x s
  · rw [ind_pos hr,ind_neg (show ¬(Frame45.short L b s x ∧ ¬region G L ℓ b x s) from fun h => h.2 hr),zero_add]
    exact (Copy50.indicator (fun t : LState G L => Frame45.short L b t x) s).2
  simp only [hr,not_false_eq_true,and_true,ind_neg (not_false : ¬False),add_zero,le_refl]

theorem quarter (hn : exp ℓ ^ 6 ≤ Fintype.card V)
    (hb : bilinear G (exp ℓ)) (he : expansion G (exp ℓ)) (hem : empirical G L ℓ b) :
    4 * Rare44.mass (fun s : LState G L => Frame45.short L b s x) ≤
      Fintype.card (LState G L) := by
  have h₁ : exp (-b/10^6) ≤ Terminal45.price ℓ := by
    unfold Terminal45.price
    exact (exp_le_exp.mpr (by linarith only [H.min,H.scale])).trans
      (le_add_of_nonneg_right (by positivity))
  have h₂ : 2*exp ℓ^350 * exp (-(exp ℓ/ℓ^10)) ≤ Centre45.price ℓ (exp ℓ^350) := by
    unfold Centre45.price
    exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
  have h₃ := Budget45.ok H.min (by positivity : 0 ≤ exp ℓ ^ 350) le_rfl (by norm_num : (0:ℝ) ≤ 1/8)
  rw [zero_add] at h₃
  have h₄ := (one_site H x hn hb he hem).trans (mul_le_mul_of_nonneg_right
    ((add_le_add h₁ h₂).trans h₃) (Nat.cast_nonneg _))
  linarith only [h₄]

end High105
#print axioms High105.terminal_mass
#print axioms High105.inside_mass
#print axioms High105.one_site
#print axioms High105.quarter
