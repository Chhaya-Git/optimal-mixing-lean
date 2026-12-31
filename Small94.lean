module
public import Test94
public import Move94

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real Penalty87 Tables92 Rare44

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    {c : V → C} {F Z : Finset V} {G : Network V} {ℓ B a fmin : ℝ}

theorem Lists.blocked_le (D : Lists c F) (G : Network V) (blank : C) (A : V → Finset C)
    (hl : 2 ≤ ℓ) (hA : ∀ x ∉ Z, A x = univ) :
    (∑ x ∈ blockedSites c blank F Z, D.chance G blank hl (retained G F) x) ≤
      D.after G hl (active c blank) (canChange G blank A) := by
  have sub : blockedSites c blank F Z ⊆ active c blank :=
    fun _ hx => mem_active.mpr (mem_blockedSites.mp hx).1
  unfold Lists.after
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun x _ _ =>
    (kernel_ind D G hl x (fun s => canChange G blank A s x)).1))
  exact sum_le_sum fun x hx =>
    (change_eq D G blank A hl x (hA x (mem_blockedSites.mp hx).2.2)).symm.le

/-- The low-flexibility alternative contradicts the first local test.
The parameter a denotes f n, where f is the proportion that can move. -/
theorem exclude_small [Nonempty V] (G : Network V) (blank : C) (A : V → Finset C)
    (c : V → C) (Z : Finset V) (hl : 2 ≤ ℓ) (hA : ∀ x ∉ Z, A x = univ)
    (h : UpperX50.Upper G ℓ 1024) (hm : columns (actual G blank A c) ℓ)
    (ha : ((flexible G blank A c).card:ℝ) ≤ a) (hb : 4 ≤ hitRate*B)
    (ho : (∑ x, ((omitted G (flexible G blank A c)
      (retained G (flexible G blank A c) x) x).card:ℝ)) ≤ a)
    (hc : B*ℓ*a < releaseCount G c blank (flexible G blank A c) Z ℓ)
    (hf : Fintype.card V*fmin ≤ a)
    (ht : (actual G blank A c).localTest G hl (active c blank) (canChange G blank A) fmin) :
    False := by
  let D := actual G blank A c
  have hi := (D.boost blank Z hl _ (retained_sub _ _) h hm ha hb ho hc).trans_le
    (D.blocked_le G blank A hl hA)
  have hp := (Nat.cast_nonneg _).trans ha
  have hm' := (abs_le.mp ht).1
  unfold flexible at ha
  unfold D at hi
  linarith only [hi,hm',hp,ha,hf]

end PaperB.Redraw93
#print axioms PaperB.Redraw93.exclude_small
