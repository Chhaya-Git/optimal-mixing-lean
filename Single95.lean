module
public import Station95
public import Column95

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Independent44 Rare44

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    {s t : V → C} {G : Network V} {blank : C} {A : V → Finset C}
    {Q : Rule G blank A} {J : Finset V}

omit [Fintype V] in
theorem indep_one (G : Network V) (x : V) : Indep G {x} := by
  intro y hy z hz
  obtain rfl := mem_singleton.mp hy
  intro h
  obtain rfl := mem_singleton.mp h
  exact G.loopless _ hz

theorem column_far (hs : Admissible G blank A s) (i : C)
    {x y : V} (hf : y ∉ near G 1 x) :
    ∑ w : Class G blank A s, col G blank A i x w.val * col G blank A i y w.val = 0 := by
  let g := col G blank A i y
  let f := fun t : V → C => ind (t x = i)
  let Q := fullRule G blank A
  have hg (u : V → C) :
      average (Q.draw u) (fun t => f t*g t) (sites G blank A {x} u).toList u =
        oneMean G blank A u x i * g u := by
    rw [← mean_eq]
    apply avg_factor
    intro t ht
    apply col_local
    apply close_agree
    intro z hz
    apply ht
    intro hm
    have hx : z = x := mem_singleton.mp (mem_inter.mp (mem_toList.mp hm)).1
    exact hf ((near_symm G 1 x y).mpr (hx ▸ hz))
  have hh := Q.stationary (indep_one G x) hs (fun t => f t*g t)
  simp only [hg] at hh
  change ∑ w : Class G blank A s, (f w.val - oneMean G blank A w.val x i) * g w.val = 0
  simp only [sub_mul,sum_sub_distrib,hh,sub_self]

theorem column_second (hs : Admissible G blank A s) (S : Finset V) (i : C)
    {d : ℕ} (hr : ∀ x, (G.nb x).card = d) :
    (∑ w : Class G blank A s, (∑ x ∈ S, col G blank A i x w.val)^2) ≤
      (S.card:ℝ)*((d:ℝ)+1)*Fintype.card (Class G blank A s) := by
  refine local_second S (fun x (w : Class G blank A s) => col G blank A i x w.val)
    (near G 1) ?_ (fun x _ w => col_bound G blank A i x w.val)
    (fun _ _ _ _ hf => column_far hs i hf)
  intro x _
  exact_mod_cast (show (near G 1 x).card ≤ d+1 by simpa using near_size hr 1 x)

end PaperB.Redraw93
#print axioms PaperB.Redraw93.column_far
#print axioms PaperB.Redraw93.column_second
