module
public import Forecast45
public import Trials45
public import First45

@[expose] public section

/-! A rare-event estimate obtained directly from graph redraws. -/
noncomputable section
open Real Finset
open scoped Classical
open Rare44 (ind ind_pos ind_neg ind_nonneg)
open PaperB Independent44 Root44 Marked44 Compose44 Clipped44 Bounded44 Window44 Predict44
open Steps44 (v z)
open Loss44 (tol)
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
open Forecast45 Cutoff45 Mask45 Groups45

namespace Local45
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
  {L : V → Finset C} {ℓ K r R B a : ℝ} {k : ℕ}
  {A S : Finset V} {g : V} {s : LState G L}

lemma removal (hskip : ∑ y : ↥A, ind (skip L (lim ℓ) s y.1) ≤ exp ℓ / ℓ^3)
    (hcost : ((univ \ L g).card : ℝ) + ((G.nb g \ A).card : ℝ) + exp ℓ / ℓ^3 ≤ k) :
    (univ \ rootSet L (lim ℓ) A s g).card ≤ k := by
  have hb := budget L (lim ℓ) A s g
  have ha : ((univ \ rootSet L (lim ℓ) A s g).card : ℝ) ≤ k := by linarith
  exact_mod_cast ha

/-- First step, with no assumption on a child distribution. -/
theorem initial (H : Window (Fintype.card C) ℓ K r R B a k 0)
    (hS : Indep G S) (hAS : A ⊆ S) (hAg : A ⊆ G.nb g)
    (hn : (A.card : ℝ) ≤ exp ℓ)
    (hbig : ∀ j ∈ A, 30 / 100 * ℓ ≤ ((act L s j).card : ℝ))
    (hcost : ((univ \ L g).card : ℝ) + ((G.nb g \ A).card : ℝ) + exp ℓ / ℓ^3 ≤ k) :
    Pass L ℓ S s g 0 := by
  have he : A ∪ (S \ A) = S := union_sdiff_of_subset hAS
  have hI : Indep G (A ∪ (S \ A)) := he.symm ▸ hS
  rw [← he]
  suffices h : forecast L ℓ (A ∪ (S \ A)) s g 0 from h.1 0 rfl
  apply conclude H hI disjoint_sdiff_self_right hAg
  intro t ht
  have hbig' (y : V) (hy : y ∈ A) : 30 / 100 * ℓ ≤ ((act L t y).card : ℝ) := by
    rw [stable_lists hI ht ⟨y,hy⟩]
    exact hbig y hy
  apply First45.first L ℓ H t hn hbig'
  apply removal _ hcost
  have hh (y : ↥A) : ind (skip L (lim ℓ) t y.1) = 0 := by
    apply ind_neg
    apply not_lt.mpr
    exact active.mpr (by linarith [H.pos, hbig' y y.2])
  simp only [hh, sum_const_zero]
  have := H.pos
  positivity

/-- For each retained good child y we redraw the branch Y y. No assumptions
    about product representations or missing-colour identities are needed. -/
theorem selected (j : Fin 4) (H : Window (Fintype.card C) ℓ K r R B a k j.succ)
    (hS : Indep G S) (hAS : A ⊆ S) (hAg : A ⊆ G.nb g)
    (hn : (A.card : ℝ) ≤ exp ℓ)
    (Y : ↥A → Finset V) (hu : Indep G (univ.biUnion Y))
    (hd : Pairwise fun y z => Disjoint (Y y) (Y z))
    (hnb : ∀ y : ↥A, ∀ v ∈ G.nb y.1, v ∈ univ.biUnion Y → v ∈ Y y)
    (hp : ∀ y : ↥A, Pass L ℓ (Y y) s y.1 j)
    (hcost : ((univ \ L g).card : ℝ) + ((G.nb g \ A).card : ℝ) + exp ℓ / ℓ^3 ≤ k) :
    (experiment L (univ.biUnion Y) (lim ℓ)).hit
      (fun t => ¬ forecast L ℓ S t g j.succ) s ≤ exp (-(exp ℓ / ℓ^10)) := by
  obtain ⟨htr, hsk⟩ := Trials45.trials (ℓ := ℓ) Y s j H.pos hn hp
  rw [hit_product L (lim ℓ) Y s hu hd]
  refine Failure44.failure H htr hsk (fun ω => forecast L ℓ S (assemble L (lim ℓ) Y s hu ω) g j.succ) ?_
  intro ω hcount hgood
  have he : A ∪ (S \ A) = S := union_sdiff_of_subset hAS
  have hI : Indep G (A ∪ (S \ A)) := he.symm ▸ hS
  rw [← he]
  apply conclude H hI disjoint_sdiff_self_right hAg
  intro t ht
  have hact (y : ↥A) : act L t y.1 = act L (ω y).1 y.1 :=
    (stable_lists hI ht y).trans (act_eq_child L (lim ℓ) Y s hu hd ω y y.1 (hnb y))
  have hs (y : ↥A) : skip L (lim ℓ) t y.1 = Trials45.sk L ℓ Y s y (ω y) := by
    unfold Trials45.sk skip
    rw [hact y]
  have hk : (univ \ rootSet L (lim ℓ) A t g).card ≤ k :=
    removal (by simp only [hs]; exact hcount) hcost
  have hf : fresh L ℓ A t = Xp (Trials45.h L ℓ Y s) ω := by
    funext i
    unfold fresh Xp
    exact prod_congr rfl fun y _ => congrArg (fun z : ℝ => 1-z) (vec_eq L (lim ℓ) (hact y) i)
  rw [hf]
  by_contra bad
  exact hgood ⟨_, subset_univ _, hk, bad⟩

end Local45
#print axioms Local45.initial
#print axioms Local45.selected
