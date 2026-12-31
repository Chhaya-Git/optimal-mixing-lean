module
public import Gate95

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Independent44 Rare44

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    {s t : V → C} {G : Network V} {blank : C} {A : V → Finset C}
    {Q : Rule G blank A} {J : Finset V}

variable {Z : Finset V} {m : ℝ}

variable {x y : V} {u : ℝ}

theorem grid_far (hs : Admissible G blank A s) (Z : Finset V) (m u : ℝ)
    (hf : y ∉ near G 3 x) :
    ∑ w : Class G blank A s, gridError G blank A Z m u x w.val *
      gridError G blank A Z m u y w.val = 0 := by
  let f := fun t => ind (short G blank A u t x)
  let g := fun t => high G blank A Z m u x t * gridError G blank A Z m u y t
  have he : (∑ w : Class G blank A s, grid G blank A Z m x w.val f * g w.val) =
      ∑ w : Class G blank A s, f w.val * g w.val := by
    refine Eq.trans ?_ ((fullRule G blank A).adapt_stationary Z m
      (Shape45.S_indep G x x x) hs (fun t => f t * g t))
    apply sum_congr rfl
    intro w _
    exact (grid_factor (w.property.valid hs) Z m u hf f).symm
  change ∑ w : Class G blank A s,
    ((f w.val - grid G blank A Z m x w.val f) * high G blank A Z m u x w.val)
      * gridError G blank A Z m u y w.val = 0
  simp only [mul_assoc]
  change ∑ w : Class G blank A s,
    (f w.val - grid G blank A Z m x w.val f) * g w.val = 0
  simp only [sub_mul,sum_sub_distrib,he,sub_self]

/-- No independence of centres and no restriction on their list lengths
is needed. The set of tested centres S is fixed within this component. -/
theorem grid_second (hs : Admissible G blank A s) (S Z : Finset V) (m u : ℝ)
    {d : ℕ} (hr : ∀ x, (G.nb x).card = d) :
    (∑ w : Class G blank A s, (∑ x ∈ S, gridError G blank A Z m u x w.val)^2) ≤
      (S.card:ℝ)*((d:ℝ)+1)^3 * Fintype.card (Class G blank A s) := by
  refine local_second S (fun x (w : Class G blank A s) => gridError G blank A Z m u x w.val)
    (near G 3) ?_ (fun x _ w => grid_bound G blank A Z m u x w.val)
    (fun _ _ _ _ hf => grid_far hs Z m u hf)
  intro x _
  exact_mod_cast near_size hr 3 x

theorem grid_tail (hs : Admissible G blank A s) (S Z : Finset V) (m u : ℝ)
    {d : ℕ} (hr : ∀ x, (G.nb x).card = d) {r : ℝ} (hr' : 0 < r) :
    ((univ.filter fun w : Class G blank A s =>
      r < |∑ x ∈ S, gridError G blank A Z m u x w.val|).card:ℝ) ≤
      S.card*((d:ℝ)+1)^3/r^2 * Fintype.card (Class G blank A s) :=
  bad_states _ hr' (grid_second hs S Z m u hr)

end PaperB.Redraw93
#print axioms PaperB.Redraw93.grid_far
#print axioms PaperB.Redraw93.grid_second
#print axioms PaperB.Redraw93.grid_tail
