module
public import Far95

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Rare44

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    {s t : V → C} {G : Network V} {blank : C} {A : V → Finset C}
    {Z : Finset V} {m u : ℝ} {i : C} {x y : V}

/-- Keep only centres with current colour i. Membership in this class can
vary across the component, but is unchanged by a redraw at the centre. -/
def colourError (G : Network V) (blank : C) (A : V → Finset C)
    (Z : Finset V) (m u : ℝ) (i : C) (x : V) (s : V → C) :=
  gridError G blank A Z m u x s * ind (s x = i)

theorem colourError_local (h : ∀ z ∈ near G 2 x, s z = t z) :
    colourError G blank A Z m u i x s = colourError G blank A Z m u i x t := by
  unfold colourError
  rw [gridError_local h, h x (near_self G 2 x)]

theorem colour_bound (G : Network V) (blank : C) (A : V → Finset C)
    (Z : Finset V) (m u : ℝ) (i : C) (x : V) (s : V → C) :
    |colourError G blank A Z m u i x s| ≤ 1 := by
  by_cases hi : s x = i
  · rw [colourError, ind_pos hi, mul_one]
    exact grid_bound G blank A Z m u x s
  · simp [colourError, ind_neg hi]

/-- Neither the centre nor the distant site is among the redrawn neighbours. -/
private theorem fixed_pair (Z : Finset V) (m : ℝ) (i : C) (hf : y ∉ near G 3 x)
    (f : (V → C) → ℝ) :
    grid G blank A Z m x s (fun t => f t * (ind (t x = i) * ind (t y = i))) =
      grid G blank A Z m x s f * (ind (s x = i) * ind (s y = i)) := by
  unfold grid
  rw [Rule.expand, Rule.expand, sum_mul]
  apply sum_congr rfl
  intro t _
  by_cases h : (fullRule G blank A).adapt Z m (Shape45.S G x x x) s t = 0
  · rw [h, zero_mul, zero_mul, zero_mul]
  unfold Rule.adapt at h
  have hx := Rule.frozen h x fun hm =>
    G.loopless x (Shape45.S_sub G x x x (mem_filter.mp hm).1)
  have hy := Rule.frozen h y fun hm => disjoint_left.mp (far_disjoint (k := 2) hf)
    (Shape45.S_sub G x x x (mem_filter.mp hm).1) (near_self G 2 y)
  rw [hx, hy, mul_assoc]

/-- Orthogonality is preserved when both centres are filtered by their
current colour, even though the set of matching sites is state dependent. -/
theorem colour_far (hs : Admissible G blank A s) (Z : Finset V) (m u : ℝ)
    (i : C) (hf : y ∉ near G 3 x) :
    ∑ w : Class G blank A s, colourError G blank A Z m u i x w.val *
      colourError G blank A Z m u i y w.val = 0 := by
  let f := fun t => ind (short G blank A u t x)
  let g := fun t : V → C => ind (t x = i) * ind (t y = i)
  let H := fun t => high G blank A Z m u x t * gridError G blank A Z m u y t
  have he : (∑ w : Class G blank A s,
      grid G blank A Z m x w.val f * g w.val * H w.val) =
      ∑ w : Class G blank A s, f w.val * g w.val * H w.val := by
    refine Eq.trans ?_ ((fullRule G blank A).adapt_stationary Z m
      (Shape45.S_indep G x x x) hs (fun t => f t * g t * H t))
    apply sum_congr rfl
    intro w _
    refine Eq.trans ?_ (grid_factor (w.property.valid hs) Z m u hf (fun t => f t * g t)).symm
    exact congrArg (· * H w.val) (fixed_pair Z m i hf f).symm
  have hz := sub_eq_zero.mpr he.symm
  rw [← sum_sub_distrib] at hz
  refine Eq.trans ?_ hz
  apply sum_congr rfl
  intro w _
  change ((f w.val - grid G blank A Z m x w.val f) * high G blank A Z m u x w.val *
      ind (w.val x = i)) * (gridError G blank A Z m u y w.val * ind (w.val y = i)) = _
  unfold g H
  ring

theorem colour_second (hs : Admissible G blank A s) (S Z : Finset V) (m u : ℝ)
    (i : C) {d : ℕ} (hr : ∀ x, (G.nb x).card = d) :
    (∑ w : Class G blank A s, (∑ x ∈ S, colourError G blank A Z m u i x w.val)^2) ≤
      (S.card:ℝ)*((d:ℝ)+1)^3 * Fintype.card (Class G blank A s) := by
  refine local_second S (fun x (w : Class G blank A s) => colourError G blank A Z m u i x w.val)
    (near G 3) ?_ (fun x _ w => colour_bound G blank A Z m u i x w.val)
    (fun _ _ _ _ hf => colour_far hs Z m u i hf)
  intro x _
  exact_mod_cast near_size hr 3 x

theorem colour_tail (hs : Admissible G blank A s) (S Z : Finset V) (m u : ℝ)
    (i : C) {d : ℕ} (hr : ∀ x, (G.nb x).card = d) {r : ℝ} (hr' : 0 < r) :
    ((univ.filter fun w : Class G blank A s =>
      r < |∑ x ∈ S, colourError G blank A Z m u i x w.val|).card:ℝ) ≤
      S.card*((d:ℝ)+1)^3/r^2 * Fintype.card (Class G blank A s) :=
  bad_states _ hr' (colour_second hs S Z m u i hr)

end PaperB.Redraw93

#print axioms PaperB.Redraw93.colourError_local
#print axioms PaperB.Redraw93.colour_bound
#print axioms PaperB.Redraw93.colour_far
#print axioms PaperB.Redraw93.colour_second
#print axioms PaperB.Redraw93.colour_tail
