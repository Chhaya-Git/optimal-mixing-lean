module
public import Local45
public import Shape45
public import Stable45

@[expose] public section

/-! Selection inside a fixed second-level experiment. -/
noncomputable section
open Real Finset
open scoped Classical
open Rare44 (ind ind_pos ind_neg ind_nonneg)
open PaperB Independent44 Root44 Marked44 Compose44 Clipped44 Bounded44 Window44 Predict44
open Steps44 (v z)
open Loss44 (tol)
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
open Forecast45 Cutoff45 Shape45

namespace Fibre45

variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
  {L : V → Finset C} {ℓ K r R B a : ℝ} {k : ℕ}
  {g p x : V} {s t : LState G L}

/-- A bound on a subexperiment that is uniform on the entire fibre. -/
theorem extend {W U : Finset V} {m : ℕ} (hU : Indep G U) (hW : W ⊆ U)
    (s : LState G L) (P : LState G L → Prop) (b : ℝ)
    (ht : ∀ t, lab L U m t = lab L U m s → (experiment L W m).hit P t ≤ b) :
    (experiment L U m).hit P s ≤ b := by
  have he : W ∪ (U \ W) = U := union_sdiff_of_subset hW
  have hi : Indep G (W ∪ (U \ W)) := he.symm ▸ hU
  rw [← he, Draw44.hit_eq_expect, Split45.split_expect L m hi disjoint_sdiff_self_right]
  apply supp_avg _ ((experiment L (U \ W) m).nonneg s) ((experiment L (U \ W) m).stochastic s)
  intro t h
  have hd : Indep G (U \ W) := Split45.indep_mono hU sdiff_subset
  obtain ⟨hoff, hon⟩ := support L m hd h
  apply ht t
  apply (lab_eq_iff L hU m s t).mpr
  constructor
  · exact fun v hv => hoff v (fun h' => hv (sdiff_subset h'))
  · intro v hv
    by_cases hw : v ∈ U \ W
    · exact hon v hw
    · rw [hoff v hw]
      unfold eff
      split_ifs
      · simp
      · exact mem_act_self L s v

lemma invariant (y : V) (hy : y ∈ I G g p x)
    (hl : lab L (U G g p x) (lim ℓ) t = lab L (U G g p x) (lim ℓ) s)
    (j : Fin 4) :
    Pass L ℓ (S G y g x) t y j ↔ Pass L ℓ (S G y g x) s y j := by
  rw [S_child_eq G hy]
  exact Stable45.stable L ℓ (U_indep G g p x) (fun v hv => mem_biUnion.mpr ⟨y,hy,hv⟩)
    (child_out G hy) (fun v hv hu => child_local G hy hv hu) hl j

lemma law_eq {A : Finset V} {m : ℕ} (hI : Indep G A)
    (hs : 0 < (experiment L A m).P s t) : lab L A m t = lab L A m s :=
  (lab_eq_iff L hI m s t).mpr (support L m hI hs)

def faults (L : V → Finset C) (ℓ : ℝ) (g p x : V) (j : Fin 4) (s : LState G L) : Finset V :=
  (I G g p x).filter (fun y => ¬ Pass L ℓ (S G y g x) s y j)

lemma count_stable (hl : lab L (U G g p x) (lim ℓ) t = lab L (U G g p x) (lim ℓ) s)
    (j : Fin 4) : faults L ℓ g p x j t = faults L ℓ g p x j s :=
  filter_congr fun y hy => not_congr (invariant y hy hl j)

/-- The fixed second projection, with all retained branches present. -/
theorem rare (j : Fin 4) (H : Window (Fintype.card C) ℓ K r R B a k j.succ)
    (g p x : V) (s : LState G L) (w : ℝ)
    (hn : ((G.nb g).card : ℝ) ≤ exp ℓ)
    (hcost : ((univ \ L g).card : ℝ) + ((G.nb g \ I G g p x).card : ℝ) + w +
      exp ℓ / ℓ^3 ≤ k) :
    (experiment L (U G g p x) (lim ℓ)).hit
      (fun t => ((faults L ℓ g p x j t).card : ℝ) ≤ w ∧
        ¬ forecast L ℓ (S G g p x) t g j.succ) s ≤ exp (-(exp ℓ / ℓ^10)) := by
  have hi := U_indep G g p x
  by_cases few : ((faults L ℓ g p x j s).card : ℝ) ≤ w
  swap
  · unfold Rare44.Experiment.hit
    refine le_trans (b:=∑ _ : LState G L, (0:ℝ)) ?_ (by simp; positivity)
    apply sum_le_sum
    intro t _
    rcases ((experiment L (U G g p x) (lim ℓ)).nonneg s t).eq_or_lt with he | hpos
    · simp only [← he, zero_mul, le_refl]
    · have hh := count_stable (law_eq hi hpos) j
      simp only [hh]
      rw [ind_neg (by intro h; exact few h.1), mul_zero]
  let F := faults L ℓ g p x j s
  let A := I G g p x \ F
  have hA : A ⊆ I G g p x := sdiff_subset
  have hAS := hA.trans (I_sub_S G g p x)
  have hAg := hAS.trans (S_sub G g p x)
  have hAn : (A.card : ℝ) ≤ exp ℓ := (Nat.cast_le.mpr (card_le_card hAg)).trans hn
  let Y' := fun y : ↥A => Y G g y.1
  let W := univ.biUnion Y'
  have hw : W ⊆ U G g p x := by
    intro v hv
    obtain ⟨y, _, hy⟩ := mem_biUnion.mp hv
    exact mem_biUnion.mpr ⟨y.1, hA y.2, hy⟩
  have hcnt : ((G.nb g \ A).card : ℝ) ≤ ((G.nb g \ I G g p x).card : ℝ) +
      ((faults L ℓ g p x j s).card : ℝ) := by
    have hsub : G.nb g \ A ⊆ (G.nb g \ I G g p x) ∪ F := by
      intro y hy
      obtain ⟨hyn, hyA⟩ := mem_sdiff.mp hy
      by_cases hf : y ∈ F
      · exact mem_union_right _ hf
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hyn, fun i => hyA (mem_sdiff.mpr ⟨i,hf⟩)⟩)
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  apply extend hi hw
  intro t ht
  have hp (y : ↥A) : Pass L ℓ (Y' y) t y.1 j := by
    have hy := hA y.2
    change Pass L ℓ (Y G g y.1) t y.1 j
    rw [← S_child_eq G hy, invariant y.1 hy ht j]
    by_contra hno
    exact (mem_sdiff.mp y.2).2 (mem_filter.mpr ⟨hy,hno⟩)
  obtain ⟨hu, hd, hnb, -⟩ := branch_data G hA
  refine (hit_mono _ (F := fun r => ¬ forecast L ℓ (S G g p x) r g j.succ)
    (fun _ h => h.2) t).trans ?_
  exact Local45.selected j H (S_indep G g p x) hAS hAg hAn Y' hu hd
    (fun y => (hnb y).2) hp (by linarith)
end Fibre45
#print axioms Fibre45.extend
#print axioms Fibre45.rare
