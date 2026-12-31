module
public import Success93

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real Penalty87

variable {V C : Type*} [Fintype C] [DecidableEq C]
    {c : V → C} {F R : Finset V} {G : Network V} {x : V} {ℓ K : ℝ}

omit [DecidableEq C] in
/-- Extra tested colours can only decrease the probability of a low count.
The two runs see the same draws. -/
theorem more_tests (qs : List (Coupon.Draw C)) (t : ℝ) {S T : Finset C} (h : S ⊆ T) :
    Coupon.run (Coupon.small t) qs T ≤ Coupon.run (Coupon.small t) qs S := by
  induction qs generalizing S T with
  | nil =>
    have hc : (S.card:ℝ) ≤ T.card := Nat.cast_le.mpr (card_le_card h)
    simp only [Coupon.run,Coupon.small]
    split_ifs <;> linarith
  | cons q qs ih =>
    rw [Coupon.run,Coupon.run]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (ih (erase_subset_erase i h)) (q.pos i)

/-- Test all alternative colours that the neighbours left fixed do not
already rule out. A test survives exactly when none of the redraws hits
that colour. -/
def candidates (G : Network V) (c : V → C) (blank : C) (R : Finset V) (x : V) :=
  (required c blank x).filter fun i => ∀ y ∈ G.nb x, y ∉ R → c y ≠ i

theorem Lists.usable_sub (D : Lists c F) (blank : C) (hr : R ⊆ G.nb x) :
    D.usable G blank R x ℓ K ⊆ candidates G c blank R x := by
  intro i hi
  obtain ⟨hi,hn,⟨y,hy,he,_⟩,_⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hi,?_⟩
  intro z hz hzr hz'
  exact hzr ((sole_user hn (hr hy) he z hz hz').symm ▸ hy)

/-- Both estimates in (released) for the entire number of available
alternative colours after independent partial redraws on R. -/
theorem Lists.released_bounds (D : Lists c F) (blank : C) (hl : 2 ≤ ℓ) (hr : R ⊆ G.nb x)
    (K : ℝ) :
    let qs := R.toList.map (D.draw hl)
    let S := candidates G c blank R x
    let m : ℝ := (D.usable G blank R x ℓ K).card
    let a := exp (-2*K)/2
    (1-exp (-a))*min (m/ℓ) 1 ≤ 1-Coupon.run (Coupon.small 0) qs S ∧
    Coupon.run (Coupon.small (a*m/(2*ℓ))) qs S ≤ exp (-a*m/(8*ℓ)) := by
  intro qs S m a
  let T := D.usable G blank R x ℓ K
  have hsub : T ⊆ S := D.usable_sub blank hr
  have hp : 0 < ℓ := by linarith
  have ha : 0 < a := by unfold a; positivity
  have ht (i : C) (hi : i ∈ T) : a/ℓ ≤ Coupon.miss qs i := by
    obtain ⟨_,hn,hy,hw⟩ := mem_filter.mp hi
    exact D.release_probability hl hr hn hy hw
  exact ⟨(hit qs T ha hp ht).trans (sub_le_sub le_rfl (more_tests qs 0 hsub)),
    (more_tests qs _ hsub).trans (few qs T ha hp ht)⟩

end PaperB.Redraw93
#print axioms PaperB.Redraw93.more_tests
#print axioms PaperB.Redraw93.Lists.released_bounds
