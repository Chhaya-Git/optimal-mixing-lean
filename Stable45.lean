module
public import Cutoff45
public import Split45

@[expose] public section

/-! # Stability of child predictions

Suppose all neighbours of a centre g that can change in the larger redraw
U belong to the smaller redraw Y. The centre itself must also be outside U.
For functions of its current colour and its available colours, redrawing
Y has the same effect as redrawing U. Consequently the prediction using Y
is constant along a fibre of the larger experiment.
-/
noncomputable section
open scoped Classical
open Real Finset
open Rare44 (ind)
open PaperB Independent44 Cutoff45
namespace Stable45

variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
  (L : V → Finset C) (ℓ : ℝ) {Y U : Finset V} {g : V} {s t : LState G L}

theorem ignore_other (hI : Indep G U) (_hY : Y ⊆ U) (hg : g ∉ U)
    (hn : ∀ v ∈ G.nb g, v ∈ U → v ∈ Y)
    (f : LState G L → ℝ)
    (hf : ∀ a b : LState G L, a.1.val g = b.1.val g → act L a g = act L b g → f a = f b)
    (a : LState G L) :
    Draw44.expect (experiment L (U \ Y) (lim ℓ)) f a = f a := by
  have hi : Indep G (U \ Y) := Split45.indep_mono hI sdiff_subset
  let X := experiment L (U \ Y) (lim ℓ) (G:=G)
  calc
    _ = ∑ b, X.P a b * f a := by
      refine sum_congr rfl fun b _ => ?_
      rcases (X.nonneg a b).eq_or_lt with h|h
      · change X.P a b * f b = X.P a b * f a
        rw [← h, zero_mul, zero_mul]
      · have ho := (Root44.support L (lim ℓ) hi h).1
        apply congrArg (fun r => X.P a b * r)
        refine hf b a (ho _ fun hy => hg (mem_sdiff.mp hy).1) ?_
        ext c
        simp only [act, mem_filter]
        refine and_congr_right fun _ => forall_congr' fun v => forall_congr' fun hv => ?_
        have hnot : v ∉ U \ Y :=
          fun hy => (mem_sdiff.mp hy).2 (hn v hv (mem_sdiff.mp hy).1)
        rw [ho _ hnot]
    _ = _ := by rw [← sum_mul, X.stochastic, one_mul]

theorem expect_full (hI : Indep G U) (hY : Y ⊆ U) (hg : g ∉ U)
    (hn : ∀ v ∈ G.nb g, v ∈ U → v ∈ Y)
    (f : LState G L → ℝ)
    (hf : ∀ a b : LState G L, a.1.val g = b.1.val g → act L a g = act L b g → f a = f b)
    (a : LState G L) :
    Draw44.expect (experiment L Y (lim ℓ)) f a =
      Draw44.expect (experiment L U (lim ℓ)) f a := by
  have he : (U \ Y) ∪ Y = U := sdiff_union_of_subset hY
  have hd : Disjoint (U \ Y) Y := disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
  have hi : Indep G ((U \ Y) ∪ Y) := by rwa [he]
  have h := Split45.split_expect L (lim ℓ) hi hd a f
  rw [he] at h
  rw [h]
  exact sum_congr rfl fun b _ => congrArg (fun z => (experiment L Y (lim ℓ)).P a b * z)
    (ignore_other L ℓ hI hY hg hn f hf b).symm

theorem stable_expect (hI : Indep G U) (hY : Y ⊆ U) (hg : g ∉ U)
    (hn : ∀ v ∈ G.nb g, v ∈ U → v ∈ Y)
    (hl : lab L U (lim ℓ) t = lab L U (lim ℓ) s)
    (f : LState G L → ℝ)
    (hf : ∀ a b : LState G L, a.1.val g = b.1.val g → act L a g = act L b g → f a = f b) :
    Draw44.expect (experiment L Y (lim ℓ)) f t =
      Draw44.expect (experiment L Y (lim ℓ)) f s := by
  rw [expect_full L ℓ hI hY hg hn f hf t, expect_full L ℓ hI hY hg hn f hf s]
  refine sum_congr rfl fun x _ => ?_
  change Rare44.ind (lab L U (lim ℓ) x = lab L U (lim ℓ) t) / _ * _ =
    Rare44.ind (lab L U (lim ℓ) x = lab L U (lim ℓ) s) / _ * _
  rw [Fibre44.size_congr (lab L U (lim ℓ)) hl, hl]

theorem stable_hit (hI : Indep G U) (hY : Y ⊆ U) (hg : g ∉ U)
    (hn : ∀ v ∈ G.nb g, v ∈ U → v ∈ Y)
    (hl : lab L U (lim ℓ) t = lab L U (lim ℓ) s) (r : ℝ) :
    (experiment L Y (lim ℓ)).hit (fun a => ((act L a g).card : ℝ) ≤ r) t =
    (experiment L Y (lim ℓ)).hit (fun a => ((act L a g).card : ℝ) ≤ r) s := by
  exact stable_expect L ℓ hI hY hg hn hl (fun a => ind (((act L a g).card : ℝ) ≤ r))
    (fun a b _ he => by rw [he])

theorem stable_out (hI : Indep G U) (hY : Y ⊆ U) (hg : g ∉ U)
    (hn : ∀ v ∈ G.nb g, v ∈ U → v ∈ Y)
    (hl : lab L U (lim ℓ) t = lab L U (lim ℓ) s) (i : C) :
    Draw44.expect (experiment L Y (lim ℓ)) (fun a => output L ℓ a g i) t =
    Draw44.expect (experiment L Y (lim ℓ)) (fun a => output L ℓ a g i) s := by
  refine stable_expect L ℓ hI hY hg hn hl (fun a => output L ℓ a g i) ?_
  intro a b hval he
  have hh : eff L (lim ℓ) a g = eff L (lim ℓ) b g := by
    unfold eff skip
    rw [he, hval]
  unfold output
  rw [Draw44.unif_p, Draw44.unif_p, hh]

theorem stable (hI : Indep G U) (hY : Y ⊆ U) (hg : g ∉ U)
    (hn : ∀ v ∈ G.nb g, v ∈ U → v ∈ Y)
    (hl : lab L U (lim ℓ) t = lab L U (lim ℓ) s) (j : Fin 4) :
    Pass L ℓ Y t g j ↔ Pass L ℓ Y s g j := by
  unfold Pass
  simp only [stable_hit L ℓ hI hY hg hn hl, stable_out L ℓ hI hY hg hn hl]

theorem end_stable (hI : Indep G U) (hY : Y ⊆ U) (hg : g ∉ U)
    (hn : ∀ v ∈ G.nb g, v ∈ U → v ∈ Y)
    (hl : lab L U (lim ℓ) t = lab L U (lim ℓ) s) :
    EndPass L ℓ Y t g ↔ EndPass L ℓ Y s g := by
  unfold EndPass
  rw [stable_hit L ℓ hI hY hg hn hl]

end Stable45
#print axioms Stable45.expect_full
#print axioms Stable45.stable
#print axioms Stable45.end_stable
