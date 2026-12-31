module
public import Update94
public import Retain94

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Real Finset Penalty87 Tables92 Rare44

variable {V C : Type*} [Fintype C] [DecidableEq C]
    {G : Network V} {x : V} {c : V → C} {F : Finset V} {ℓ : ℝ}

theorem interpret (q : V → Coupon.Draw C) (blank : C)
    (g : Finset C → ℝ) (ys : List V) (s : V → C)
    (hd : ys.Nodup) (hs : ∀ y ∈ ys, y ∈ G.nb x) :
    average q (fun t => g (candidates G t blank ∅ x)) ys s =
    Coupon.run g (ys.map q) (candidates G s blank ys.toFinset x) := by
  induction ys generalizing s with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨hne,hnd⟩ := List.nodup_cons.mp hd
    have hy := hs y (by simp)
    have hys (z : V) (hz : z ∈ ys) := hs z (List.mem_cons_of_mem _ hz)
    rw [average,List.map_cons,Coupon.run,List.toFinset_cons]
    apply sum_congr rfl
    intro i _
    rw [ih _ hnd hys, update_candidates s blank i hy (by simpa using hne)]
    congr 3
    exact Subsingleton.elim _ _

def Lists.kernel (D : Lists c F) (G : Network V) (hl : 2 ≤ ℓ) (x : V)
    (g : (V → C) → ℝ) :=
  average (D.draw hl) g (retained G F x).toList c

theorem Lists.kernel_eq (D : Lists c F) (G : Network V) (blank : C)
    (hl : 2 ≤ ℓ) (x : V) (g : Finset C → ℝ) :
    D.kernel G hl x (fun s => g (candidates G s blank ∅ x)) =
    Coupon.run g ((retained G F x).toList.map (D.draw hl))
      (candidates G c blank (retained G F x) x) := by
  have h (y : V) (hy : y ∈ (retained G F x).toList) : y ∈ G.nb x :=
    retained_sub G F x (mem_toList.mp hy)
  rw [kernel,interpret _ _ _ _ _ (nodup_toList _) h,toList_toFinset]

end PaperB.Redraw93
#print axioms PaperB.Redraw93.interpret
#print axioms PaperB.Redraw93.Lists.kernel_eq
