module
public import Split59

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Trim59
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}


open Local56 Independent44 Lift52
open Star53 (act)
variable {C : Type*} {G N : Network V} {S : V → Finset C}
    {i : C} {t : LState G S} {x y : V} {b z : ℝ} {s r : Space i t}
    {F : Space i t → V → ℝ}

open Rows55
variable {D : Finset V} {U : Finset V}

open Next57
variable {H : ℝ} {w : Space i t → ℝ}

variable {v : V} {W : V → V → ℝ} {R h : ℝ}

variable {D' : V → Finset V}

structure Directed (G N : Network V) (D : V → Finset V) (h : ℝ) : Prop where
  sub : ∀ x, D x ⊆ G.nb x
  cap : ∀ x, ((D x).card : ℝ) ≤ h
  keep : ∀ x, N.nb x ⊆ G.nb x
  cover : ∀ x y, y ∈ G.nb x →
    ((if y ∈ N.nb x then 1 else 0) : ℝ) +
      (if y ∈ D x then 1 else 0) + (if x ∈ D y then 1 else 0) = 1

lemma remove (g : Directed G N D' h) (f : V → V → ℝ)
    (hf : ∀ x y, f x y = f y x) :
    edges N f - edges G f = 2 * ∑ x, ∑ y ∈ D' x, - f x y := by
  let q := fun x y => if y ∈ D' x then f x y else 0
  let p := fun x y => if y ∈ N.nb x then f x y else 0
  have a : edges G p = edges N f := by
    refine sum_congr rfl fun x _ => ?_
    rw [←sum_filter]
    have e : (G.nb x).filter (· ∈ N.nb x) = N.nb x :=
      filter_mem_eq_inter.trans (inter_eq_right.mpr (g.keep x))
    rw [e]
  have b : edges G q = ∑ x, ∑ y ∈ D' x, f x y := by
    refine sum_congr rfl fun x _ => ?_
    rw [←sum_filter]
    have e : (G.nb x).filter (· ∈ D' x) = D' x :=
      filter_mem_eq_inter.trans (inter_eq_right.mpr (g.sub x))
    rw [e]
  have c : edges G f = edges G p + (2*1)*edges G q := by
    rw [←both]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y hy => ?_
    have k := congrArg (· * f x y) (g.cover x y hy)
    dsimp only [p,q]
    rw [hf y x]
    simp only [add_mul,ite_mul,one_mul,zero_mul] at k
    rw [one_mul,←add_assoc,k]
  rw [c,a,b]
  simp only [sum_neg_distrib]
  ring

end Trim59
