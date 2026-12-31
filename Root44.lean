module
public import Draw44

@[expose] public section

set_option linter.unusedSectionVars false

/-! # Root44: short-root probability for the list redraw at an independent set of neighbours

Next link after `Draw44.window_toList`, towards the `0.30 ℓ` statement of `Sweep.tex`
(end of the marked-site test).  Ordinary case, uniform measure, arbitrary site lists `L`.

Fix a root `g`, an independent set `A ⊆ G.nb g` and a start `s`.

* `skips L m A s`     : the skipped sites of `A` (actual list shorter than `m`).
* `rootSet L m A s g` : `L g` with the colours at `G.nb g \ A` and at skipped `y ∈ A` removed.
* `rootSet_sdiff`     : for every output `t` with `0 < P s t`,
                        `rootSet \ A.image t = act L t g` (the actual legal list at `g` in `t`).
* `card_rootSet`      : `|L g| ≤ |rootSet| + |G.nb g \ A| + |skips|`.
* `atom`              : for `2 ≤ m`, a colour of `rootSet` in an effective list on `A` forces at
                        least two colours there (the atom `≤ 1/2` test of `Draw44.window`).
* `inv_sum`           : `∑_{y ∈ A} 1/|eff y| ≤ |skips| + |A|/m` for `1 ≤ m`.
* `short_root`        : with `|skips| ≤ k`, `D = |L g| - |G.nb g \ A| - k`, `0 ≤ a`,
                        cost `|A| + 2 (k + |A|/m) ≤ D a` and size `0.49 ℓ ≤ D e^{-a}`,
                        `P(|act L t g| ≤ 0.30 ℓ) ≤ e^{-ℓ/30}`.  No row hypotheses.
* `banned_short_root` : the same on `↥(G.banned W x i U)` via `bannedEquiv`, with the actual
                        list written as `banList g ∩ G.legal g t`.
-/

noncomputable section
open scoped Classical
open Finset Real
open Rare44 (ind ind_pos ind_neg ind_nonneg mass Experiment)

namespace Root44
open PaperB Independent44

variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} (L : V → Finset C) (m : ℕ)

/-! ### The prescribed colour set at the root -/

/-- The skipped sites of `A`. -/
def skips (A : Finset V) (s : LState G L) : Finset V := A.filter fun y => skip L m s y

/-- `L g` minus the colours at the other neighbours `G.nb g \ A` and at the skipped `y ∈ A`. -/
def rootSet (A : Finset V) (s : LState G L) (g : V) : Finset C :=
  (L g).filter fun c =>
    (∀ z ∈ G.nb g \ A, c ≠ s.1.val z) ∧ ∀ y ∈ skips L m A s, c ≠ s.1.val y

lemma mem_skips {A : Finset V} {s : LState G L} {y : V} :
    y ∈ skips L m A s ↔ y ∈ A ∧ skip L m s y := by
  rw [skips, mem_filter]

lemma mem_rootSet {A : Finset V} {s : LState G L} {g : V} {c : C} :
    c ∈ rootSet L m A s g ↔
      c ∈ L g ∧ (∀ z ∈ G.nb g \ A, c ≠ s.1.val z) ∧ ∀ y ∈ skips L m A s, c ≠ s.1.val y := by
  rw [rootSet, mem_filter]

lemma eff_of_skip {s : LState G L} {y : V} (h : skip L m s y) : eff L m s y = {s.1.val y} := by
  simp only [eff, h, ite_true]

lemma eff_of_not_skip {s : LState G L} {y : V} (h : ¬ skip L m s y) :
    eff L m s y = act L s y := by
  simp only [eff, h, ite_false]

variable {A : Finset V}

/-- Outputs of positive probability agree with `s` off `A` and lie in the effective lists. -/
lemma support (hA : Indep G A) {s t : LState G L} (h : 0 < (experiment L A m).P s t) :
    (∀ v ∉ A, t.1.val v = s.1.val v) ∧ ∀ y ∈ A, t.1.val y ∈ eff L m s y := by
  rw [← lab_eq_iff L hA m s t]
  by_contra hc
  rw [P_eq L m hA, ind_neg hc, zero_div] at h
  exact lt_irrefl _ h

/-- **The remaining set is the actual legal list.**  For every output `t` of positive
probability, `rootSet` minus the new colours on `A` is the actual list at `g` in `t`. -/
theorem rootSet_sdiff (hA : Indep G A) {g : V} (hAg : A ⊆ G.nb g) (s t : LState G L)
    (h : 0 < (experiment L A m).P s t) :
    rootSet L m A s g \ A.image t.1.val = act L t g := by
  obtain ⟨hoff, hin⟩ := support L m hA h
  ext c
  unfold act
  rw [mem_sdiff, mem_filter]
  constructor
  · rintro ⟨hc, himg⟩
    obtain ⟨hL, hnb, -⟩ := (mem_rootSet L m).mp hc
    refine ⟨hL, fun z hz => ?_⟩
    by_cases hzA : z ∈ A
    · intro hcz
      exact himg (mem_image.mpr ⟨z, hzA, hcz.symm⟩)
    · rw [hoff z hzA]
      exact hnb z (mem_sdiff.mpr ⟨hz, hzA⟩)
  · rintro ⟨hL, hnb⟩
    refine ⟨(mem_rootSet L m).mpr ⟨hL, fun z hz => ?_, fun y hy => ?_⟩, fun himg => ?_⟩
    · obtain ⟨hz, hzA⟩ := mem_sdiff.mp hz
      rw [← hoff z hzA]
      exact hnb z hz
    · obtain ⟨hyA, hsk⟩ := (mem_skips L m).mp hy
      have hty : t.1.val y = s.1.val y := by
        have := hin y hyA
        rwa [eff_of_skip L m hsk, mem_singleton] at this
      rw [← hty]
      exact hnb y (hAg hyA)
    · obtain ⟨y, hyA, hy⟩ := mem_image.mp himg
      exact hnb y (hAg hyA) hy.symm

/-- **Size of the remaining set.**  `|rootSet| ≥ |L g| - |G.nb g \ A| - |skips|`. -/
theorem card_rootSet (s : LState G L) (g : V) :
    (L g).card ≤ (rootSet L m A s g).card + (G.nb g \ A).card + (skips L m A s).card := by
  have hsub : L g ⊆ rootSet L m A s g ∪
      ((G.nb g \ A).image s.1.val ∪ (skips L m A s).image s.1.val) := by
    intro c hc
    by_cases h1 : c ∈ (G.nb g \ A).image s.1.val
    · exact mem_union_right _ (mem_union_left _ h1)
    by_cases h2 : c ∈ (skips L m A s).image s.1.val
    · exact mem_union_right _ (mem_union_right _ h2)
    refine mem_union_left _ ((mem_rootSet L m).mpr ⟨hc, fun z hz hcz => ?_, fun y hy hcy => ?_⟩)
    · exact h1 (mem_image.mpr ⟨z, hz, hcz.symm⟩)
    · exact h2 (mem_image.mpr ⟨y, hy, hcy.symm⟩)
  have e1 := card_le_card hsub
  have e2 := card_union_le (rootSet L m A s g)
    ((G.nb g \ A).image s.1.val ∪ (skips L m A s).image s.1.val)
  have e3 := card_union_le ((G.nb g \ A).image s.1.val) ((skips L m A s).image s.1.val)
  have e4 := card_image_le (s := G.nb g \ A) (f := s.1.val)
  have e5 := card_image_le (s := skips L m A s) (f := s.1.val)
  omega

/-- **Atom test.**  For `2 ≤ m`, a colour of `rootSet` lying in an effective list on `A` forces
that list to have at least two colours: skipped lists are `{s y}`, which `rootSet` avoids. -/
theorem atom (hm : 2 ≤ m) (s : LState G L) (g : V) :
    ∀ y ∈ A, ∀ i ∈ rootSet L m A s g, i ∈ eff L m s y → 2 ≤ (eff L m s y).card := by
  intro y hy i hi hie
  by_cases hsk : skip L m s y
  · exfalso
    rw [eff_of_skip L m hsk, mem_singleton] at hie
    exact ((mem_rootSet L m).mp hi).2.2 y ((mem_skips L m).mpr ⟨hy, hsk⟩) hie
  · rw [eff_of_not_skip L m hsk]
    unfold skip at hsk
    omega

/-- **Inverse effective sizes.**  `∑_{y ∈ A} 1/|eff y| ≤ |skips| + |A|/m` for `1 ≤ m`. -/
theorem inv_sum (hm : 1 ≤ m) (s : LState G L) :
    ∑ y ∈ A, 1 / ((eff L m s y).card : ℝ) ≤ (skips L m A s).card + A.card / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have term : ∀ y ∈ A, 1 / ((eff L m s y).card : ℝ) ≤ ind (skip L m s y) + 1 / m := by
    intro y _
    by_cases hsk : skip L m s y
    · rw [eff_of_skip L m hsk, card_singleton, ind_pos hsk]
      have : (0 : ℝ) ≤ 1 / m := by positivity
      push_cast
      linarith
    · rw [eff_of_not_skip L m hsk, ind_neg hsk, zero_add]
      have hcard : (m : ℝ) ≤ (act L s y).card := by
        unfold skip at hsk
        exact_mod_cast not_lt.mp hsk
      exact one_div_le_one_div_of_le hm' hcard
  calc ∑ y ∈ A, 1 / ((eff L m s y).card : ℝ)
      ≤ ∑ y ∈ A, (ind (skip L m s y) + 1 / m) := sum_le_sum term
    _ = (skips L m A s).card + A.card / m := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one_div]
      congr 1
      simp only [ind]
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      rfl

/-! ### The short-root probability -/

/-- The event `|act L t g| ≤ r` has the same probability as `|rootSet \ outputs| ≤ r`. -/
theorem hit_act_eq (hA : Indep G A) {g : V} (hAg : A ⊆ G.nb g) (s : LState G L) (r : ℝ) :
    (experiment L A m).hit (fun t => ((act L t g).card : ℝ) ≤ r) s =
      (experiment L A m).hit
        (fun t => ((rootSet L m A s g \ A.image t.1.val).card : ℝ) ≤ r) s := by
  simp only [Rare44.Experiment.hit]
  refine sum_congr rfl fun t _ => ?_
  rcases ((experiment L A m).nonneg s t).lt_or_eq with hpos | hzero
  · rw [rootSet_sdiff L m hA hAg s t hpos]
  · rw [← hzero, zero_mul, zero_mul]

/-- **Short-root probability, real site lists.**  Independent `A ⊆ G.nb g`, threshold `2 ≤ m`,
at most `k` skipped sites in `A`, and with `D = |L g| - |G.nb g \ A| - k`:
cost `|A| + 2 (k + |A|/m) ≤ D a` (`0 ≤ a`) and size `0.49 ℓ ≤ D e^{-a}`.  Then the actual list
at `g` after the redraw has at most `0.30 ℓ` colours with probability at most `e^{-ℓ/30}`. -/
theorem short_root (hm : 2 ≤ m) (hA : Indep G A) {g : V} (hAg : A ⊆ G.nb g) (s : LState G L)
    {k : ℕ} (hk : (skips L m A s).card ≤ k) {a : ℝ} (ha : 0 ≤ a) {ℓ : ℝ} (hl : 0 ≤ ℓ)
    (hcost : (A.card : ℝ) + 2 * (k + A.card / m) ≤
      (((L g).card : ℝ) - (G.nb g \ A).card - k) * a)
    (hsize : 49 / 100 * ℓ ≤ (((L g).card : ℝ) - (G.nb g \ A).card - k) * exp (-a)) :
    (experiment L A m).hit (fun t => ((act L t g).card : ℝ) ≤ 30 / 100 * ℓ) s ≤
      exp (-ℓ / 30) := by
  have hD : ((L g).card : ℝ) - (G.nb g \ A).card - k ≤ (rootSet L m A s g).card := by
    have h1 : ((L g).card : ℝ) ≤
        (rootSet L m A s g).card + (G.nb g \ A).card + (skips L m A s).card := by
      exact_mod_cast card_rootSet L m s g
    have h2 : ((skips L m A s).card : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rw [hit_act_eq L m hA hAg s]
  refine Draw44.window_toList L m hA s (rootSet L m A s g) a hl (atom L m hm s g) ?_ ?_
  · have h1 := inv_sum L m (A := A) (by omega) s
    have h2 : ((skips L m A s).card : ℝ) ≤ k := by exact_mod_cast hk
    have h3 := mul_le_mul_of_nonneg_right hD ha
    linarith
  · exact hsize.trans (mul_le_mul_of_nonneg_right hD (exp_pos _).le)

/-! ### Transfer to the banned state -/

section Banned
variable (W : Finset V) (x : V) (i : G.State C) (U : Finset V)

/-- **Short-root probability on `↥(G.banned W x i U)`.**  The site lists are
`banList G W x i U`, and the actual list at `g` of an output `t` is `banList g ∩ G.legal g t`. -/
theorem banned_short_root (hm : 2 ≤ m) (hA : Indep G A) {g : V} (hAg : A ⊆ G.nb g)
    (s : ↥(G.banned W x i U)) {k : ℕ}
    (hk : (skips (banList G W x i U) m A (bannedEquiv G W x i U s)).card ≤ k)
    {a : ℝ} (ha : 0 ≤ a) {ℓ : ℝ} (hl : 0 ≤ ℓ)
    (hcost : (A.card : ℝ) + 2 * (k + A.card / m) ≤
      (((banList G W x i U g).card : ℝ) - (G.nb g \ A).card - k) * a)
    (hsize : 49 / 100 * ℓ ≤
      (((banList G W x i U g).card : ℝ) - (G.nb g \ A).card - k) * exp (-a)) :
    (bannedExperiment W x i U A m).hit
        (fun t => ((banList G W x i U g ∩ G.legal g t.1).card : ℝ) ≤ 30 / 100 * ℓ) s ≤
      exp (-ℓ / 30) := by
  calc (bannedExperiment W x i U A m).hit
        (fun t => ((banList G W x i U g ∩ G.legal g t.1).card : ℝ) ≤ 30 / 100 * ℓ) s
      = ∑ t, (experiment (banList G W x i U) A m).P (bannedEquiv G W x i U s)
            (bannedEquiv G W x i U t) *
          ind (((act (banList G W x i U) (bannedEquiv G W x i U t) g).card : ℝ) ≤
            30 / 100 * ℓ) := by
        simp only [Rare44.Experiment.hit]
        refine sum_congr rfl fun t _ => ?_
        rw [bannedExperiment_P, banned_act]
    _ = (experiment (banList G W x i U) A m).hit
          (fun t => ((act (banList G W x i U) t g).card : ℝ) ≤ 30 / 100 * ℓ)
          (bannedEquiv G W x i U s) :=
        Equiv.sum_comp (bannedEquiv G W x i U) (fun u =>
          (experiment (banList G W x i U) A m).P (bannedEquiv G W x i U s) u *
            ind (((act (banList G W x i U) u g).card : ℝ) ≤ 30 / 100 * ℓ))
    _ ≤ exp (-ℓ / 30) :=
        short_root (banList G W x i U) m hm hA hAg _ hk ha hl hcost hsize

end Banned

end Root44

#print axioms Root44.mem_rootSet
#print axioms Root44.support
#print axioms Root44.rootSet_sdiff
#print axioms Root44.card_rootSet
#print axioms Root44.atom
#print axioms Root44.inv_sum
#print axioms Root44.hit_act_eq
#print axioms Root44.short_root
#print axioms Root44.banned_short_root
