module
public import Rare44

@[expose] public section

set_option linter.unusedSectionVars false

/-! # Fibre44: the independent local experiments of `Sweep.tex` and `Levels.tex`

Ordinary case (`F = 1`), uniform (counting) measure on a finite `Ω`.  Nothing here mentions
the graph; the experiments are described only by a labelling and a product structure on each
fibre.

* `redraw L`          : for ANY labelling `L : Ω → β`, the uniform redraw on the fibre through
                        `ω`, `P ω ω' = 1_{L ω' = L ω} / |fibre ω|`, as a `Rare44.Experiment`.
* `redraw_hit`        : `hit E ω = |{ω' : L ω' = L ω, E ω'}| / |fibre ω|`, the fraction of `E`
                        in the fibre; `redraw_hit_congr`: it is constant on fibres.
* `pi_mass`           : on a dependent product `∀ i, S i` the count of a coordinatewise event
                        is the product of the coordinate counts.
* `fibre_prod`        : if the fibre through `ω` is in bijection `e` with `∀ i, S i` and each
                        `E i` depends on the fibre only through the `i`-th coordinate (`hEB`),
                        then for every finite set of children `I`,
                        `hit (⋂_{i ∈ I} E i) ω = ∏_{i ∈ I} |B i| / |S i|`.
* `child_hit`         : the per-child bad fraction `|B i| / |S i|` is `hit (E i) ω`.
* `atLeast E h`       : the centre event `A_z` of `Levels.tex`: at least `h` children are bad.
* `atLeast_tail`      : union bound over `h`-subsets: `hit (A_z) ω ≤ (d choose h) p^h` when every
                        per-child bad fraction is `≤ p`, `0 ≤ p`, and `#children ≤ d`.
* `atLeast_tail_hit`  : same with the per-child hypothesis stated as `hit (E i) ω ≤ p`.
* `atLeast_tail_all`, `atLeast_mass` : every fibre carries its own product structure (spaces,
                        bijection and per-child sets may depend on `ω`); the bound then holds
                        from every start, and `Rare44.rare_count` gives
                        `|A_z| ≤ (d choose h) p^h |Ω|`.

The fibre data may depend on `ω` (and hence on the label): every per-fibre statement is for a
fixed `ω` with its own `S`, `e`, `B`, and `atLeast_tail_all` takes them as functions of `ω`.
-/

noncomputable section
open scoped Classical
open Finset
open Rare44 (ind ind_pos ind_neg ind_nonneg mass Experiment)

namespace Fibre44

lemma ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [ind, hp, hq]

lemma ind_forall {ι : Type*} [Fintype ι] (P : ι → Prop) : ind (∀ i, P i) = ∏ i, ind (P i) := by
  by_cases h : ∀ i, P i
  · rw [ind_pos h]
    exact (prod_eq_one fun i _ => ind_pos (h i)).symm
  · obtain ⟨i, hi⟩ := not_forall.mp h
    rw [ind_neg h]
    exact (prod_eq_zero (mem_univ i) (ind_neg hi)).symm

lemma mass_nonneg {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : 0 ≤ mass E :=
  sum_nonneg fun _ _ => ind_nonneg _

lemma mass_congr {Ω : Type*} [Fintype Ω] {A B : Ω → Prop} (h : ∀ ω, A ω ↔ B ω) :
    mass A = mass B := by
  have : A = B := funext fun ω => propext (h ω)
  rw [this]

lemma mass_true {Ω : Type*} [Fintype Ω] : mass (fun _ : Ω => True) = Fintype.card Ω := by
  simp [mass, ind]

/-! ### The uniform redraw on the fibres of a labelling -/

section Redraw
variable {Ω β : Type*} [Fintype Ω] (L : Ω → β)

/-- Size of the fibre of `L` through `ω`. -/
def size (ω : Ω) : ℝ := mass (fun ω' => L ω' = L ω)

lemma size_pos (ω : Ω) : 0 < size L ω := by
  have h : ind (L ω = L ω) ≤ size L ω :=
    single_le_sum (f := fun ω' => ind (L ω' = L ω)) (fun _ _ => ind_nonneg _) (mem_univ ω)
  rw [ind_pos rfl] at h
  linarith

lemma size_congr {ω ω' : Ω} (h : L ω' = L ω) : size L ω' = size L ω := by
  unfold size
  rw [h]

/-- Uniform redraw on the fibre through the start: any labelling gives an experiment. -/
def redraw : Experiment Ω where
  P ω ω' := ind (L ω' = L ω) / size L ω
  nonneg ω _ := div_nonneg (ind_nonneg _) (size_pos L ω).le
  stochastic ω := by
    rw [← sum_div]
    exact div_self (size_pos L ω).ne'
  stationary ω' := by
    have h : ∀ ω, ind (L ω' = L ω) / size L ω = ind (L ω = L ω') / size L ω' := by
      intro ω
      by_cases hL : L ω = L ω'
      · rw [size_congr L hL, ind_pos hL, ind_pos hL.symm]
      · rw [ind_neg hL, ind_neg (Ne.symm hL), zero_div, zero_div]
    rw [sum_congr rfl fun ω _ => h ω, ← sum_div]
    exact div_self (size_pos L ω').ne'

lemma redraw_P (ω ω' : Ω) : (redraw L).P ω ω' = ind (L ω' = L ω) / size L ω := rfl

/-- The hit probability of the redraw is the fraction of the event in the fibre. -/
theorem redraw_hit (E : Ω → Prop) (ω : Ω) :
    (redraw L).hit E ω = mass (fun ω' => L ω' = L ω ∧ E ω') / size L ω := by
  simp only [Experiment.hit, redraw_P, mass, ind_and, sum_div]
  exact sum_congr rfl fun _ _ => by ring

/-- Count form: `|fibre ω| · hit E ω = |fibre ω ∩ E|`. -/
theorem redraw_hit_count (E : Ω → Prop) (ω : Ω) :
    size L ω * (redraw L).hit E ω = mass (fun ω' => L ω' = L ω ∧ E ω') := by
  rw [redraw_hit, mul_div_cancel₀ _ (size_pos L ω).ne']

/-- The hit probability depends on the start only through its label. -/
theorem redraw_hit_congr (E : Ω → Prop) {ω ω' : Ω} (h : L ω' = L ω) :
    (redraw L).hit E ω' = (redraw L).hit E ω := by
  rw [redraw_hit, redraw_hit, size_congr L h, h]

end Redraw

/-! ### Product structure on a fibre -/

section Product
variable {ι : Type*} [Fintype ι] {S : ι → Type*} [∀ i, Fintype (S i)]

/-- Counting on a dependent product: coordinatewise events multiply. -/
theorem pi_mass (C : ∀ i, S i → Prop) :
    mass (fun f : (∀ i, S i) => ∀ i, C i (f i)) = ∏ i, mass (C i) := by
  simp only [mass, ind_forall]
  exact (Fintype.prod_sum fun i s => ind (C i s)).symm

lemma mass_imp (I : Finset ι) (B : ∀ i, S i → Prop) (i : ι) :
    mass (fun s : S i => i ∈ I → B i s) =
      if i ∈ I then mass (B i) else (Fintype.card (S i) : ℝ) := by
  by_cases hi : i ∈ I
  · simp only [hi, ite_true]
    exact mass_congr fun s => by simp
  · simp only [hi, ite_false]
    rw [← mass_true]
    exact mass_congr fun s => by simp

variable {Ω β : Type*} [Fintype Ω] (L : Ω → β)

/-- Transport of a fibre count along a bijection of the fibre with a product. -/
theorem mass_transfer (ω : Ω) (e : {ω' // L ω' = L ω} ≃ ∀ i, S i) (Q : Ω → Prop) :
    mass (fun ω' => L ω' = L ω ∧ Q ω') = mass (fun f : (∀ i, S i) => Q (e.symm f).1) := by
  have h1 : ∀ ω', ind (L ω' = L ω ∧ Q ω') = if L ω' = L ω then ind (Q ω') else 0 := by
    intro ω'
    by_cases h : L ω' = L ω <;> simp [ind, h]
  rw [mass, mass, sum_congr rfl fun ω' _ => h1 ω', ← sum_filter,
    sum_subtype (p := fun x => L x = L ω) _ (fun x => by simp) (fun ω' => ind (Q ω'))]
  exact (e.symm.sum_comp (fun x => ind (Q x.1))).symm

/-- Joint count on the fibre of the children events in `I`, as a product. -/
theorem fibre_count (ω : Ω) (e : {ω' // L ω' = L ω} ≃ ∀ i, S i)
    (E : ι → Ω → Prop) (B : ∀ i, S i → Prop)
    (hEB : ∀ i (x : {ω' // L ω' = L ω}), E i x.1 ↔ B i (e x i)) (I : Finset ι) :
    mass (fun ω' => L ω' = L ω ∧ ∀ i ∈ I, E i ω') =
      ∏ i, (if i ∈ I then mass (B i) else (Fintype.card (S i) : ℝ)) := by
  rw [mass_transfer L ω e]
  have h : ∀ f : (∀ i, S i), (∀ i ∈ I, E i (e.symm f).1) ↔ ∀ i, i ∈ I → B i (f i) := by
    intro f
    refine forall_congr' fun i => imp_congr_right fun _ => ?_
    rw [hEB i (e.symm f), e.apply_symm_apply]
  rw [mass_congr h]
  exact (pi_mass (fun i s => i ∈ I → B i s)).trans (prod_congr rfl fun i _ => mass_imp I B i)

/-- Each per-child space is nonempty, since the fibre contains its base point. -/
lemma card_S_pos (ω : Ω) (e : {ω' // L ω' = L ω} ≃ ∀ i, S i) (i : ι) :
    (0 : ℝ) < Fintype.card (S i) :=
  Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨e ⟨ω, rfl⟩ i⟩)

theorem size_eq_prod (ω : Ω) (e : {ω' // L ω' = L ω} ≃ ∀ i, S i) :
    size L ω = ∏ i, (Fintype.card (S i) : ℝ) := by
  have h := fibre_count L ω e (fun _ _ => True) (fun _ _ => True) (fun _ _ => Iff.rfl) ∅
  simp only [notMem_empty, ite_false] at h
  rw [← h]
  exact mass_congr fun ω' => by simp

/-- **Independence on the fibre.**  If the fibre through `ω` is in bijection with the product of
the per-child spaces and each `E i` is read off the `i`-th coordinate, then simultaneous
restrictions have product probability under the redraw. -/
theorem fibre_prod (ω : Ω) (e : {ω' // L ω' = L ω} ≃ ∀ i, S i)
    (E : ι → Ω → Prop) (B : ∀ i, S i → Prop)
    (hEB : ∀ i (x : {ω' // L ω' = L ω}), E i x.1 ↔ B i (e x i)) (I : Finset ι) :
    (redraw L).hit (fun ω' => ∀ i ∈ I, E i ω') ω =
      ∏ i ∈ I, mass (B i) / Fintype.card (S i) := by
  have hI := prod_ite_mem univ I (fun i => mass (B i) / Fintype.card (S i))
  rw [univ_inter] at hI
  rw [redraw_hit, fibre_count L ω e E B hEB I, size_eq_prod L ω e, ← prod_div_distrib, ← hI]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ I
  · simp only [hi, ite_true]
  · simp only [hi, ite_false, div_self (card_S_pos L ω e i).ne']

/-- The per-child bad fraction is the hit probability of that child's event. -/
theorem child_hit (ω : Ω) (e : {ω' // L ω' = L ω} ≃ ∀ i, S i)
    (E : ι → Ω → Prop) (B : ∀ i, S i → Prop)
    (hEB : ∀ i (x : {ω' // L ω' = L ω}), E i x.1 ↔ B i (e x i)) (i : ι) :
    (redraw L).hit (E i) ω = mass (B i) / Fintype.card (S i) := by
  have h := fibre_prod L ω e E B hEB {i}
  rw [prod_singleton] at h
  rw [← h]
  unfold Experiment.hit
  exact sum_congr rfl fun ω' _ => by simp

end Product

/-! ### The centre event `A_z`: at least `h` bad children -/

section Tail
variable {Ω : Type*} [Fintype Ω] {ι : Type*} [Fintype ι]

/-- `A_z`: at least `h` of the children events hold. -/
def atLeast (E : ι → Ω → Prop) (h : ℕ) (ω : Ω) : Prop :=
  h ≤ (univ.filter fun i => E i ω).card

lemma ind_atLeast_le (E : ι → Ω → Prop) (h : ℕ) (ω : Ω) :
    ind (atLeast E h ω) ≤ ∑ I ∈ powersetCard h (univ : Finset ι), ind (∀ i ∈ I, E i ω) := by
  by_cases hA : atLeast E h ω
  · obtain ⟨t, ht, htc⟩ := exists_subset_card_eq hA
    have hmem : t ∈ powersetCard h (univ : Finset ι) := mem_powersetCard.mpr ⟨subset_univ t, htc⟩
    have hall : ∀ i ∈ t, E i ω := fun i hi => (mem_filter.mp (ht hi)).2
    rw [ind_pos hA]
    calc (1 : ℝ) = ind (∀ i ∈ t, E i ω) := (ind_pos hall).symm
      _ ≤ _ := single_le_sum (f := fun I => ind (∀ i ∈ I, E i ω))
          (fun _ _ => ind_nonneg _) hmem
  · rw [ind_neg hA]
    exact sum_nonneg fun _ _ => ind_nonneg _

/-- Union bound for any experiment: a pointwise cover by indicators passes to `hit`. -/
lemma hit_le_sum (X : Experiment Ω) {κ : Type*} (T : Finset κ) (A : Ω → Prop)
    (F : κ → Ω → Prop) (h : ∀ ω', ind (A ω') ≤ ∑ k ∈ T, ind (F k ω')) (ω : Ω) :
    X.hit A ω ≤ ∑ k ∈ T, X.hit (F k) ω := by
  unfold Experiment.hit
  rw [Finset.sum_comm]
  refine sum_le_sum fun ω' _ => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (h ω') (X.nonneg ω ω')

/-- `hit (A_z) ≤ ∑_{|I| = h} hit (⋂_{i ∈ I} E i)` for any experiment. -/
lemma atLeast_hit_le (X : Experiment Ω) (E : ι → Ω → Prop) (h : ℕ) (ω : Ω) :
    X.hit (atLeast E h) ω ≤
      ∑ I ∈ powersetCard h (univ : Finset ι), X.hit (fun ω' => ∀ i ∈ I, E i ω') ω :=
  hit_le_sum X _ _ _ (ind_atLeast_le E h) ω

variable {β : Type*} (L : Ω → β) {S : ι → Type*} [∀ i, Fintype (S i)]

/-- **Tail of `A_z` on one fibre.**  Assumptions: the fibre through `ω` is in bijection `e`
with `∀ i, S i`; `E i` is read off coordinate `i` through `B i`; every per-child bad fraction
`|B i| / |S i|` is at most `p ≥ 0`; there are at most `d` children.  Then the redraw ends in
`A_z = {at least h children bad}` with probability at most `(d choose h) p^h`. -/
theorem atLeast_tail (ω : Ω) (e : {ω' // L ω' = L ω} ≃ ∀ i, S i)
    (E : ι → Ω → Prop) (B : ∀ i, S i → Prop)
    (hEB : ∀ i (x : {ω' // L ω' = L ω}), E i x.1 ↔ B i (e x i))
    (p : ℝ) (hp0 : 0 ≤ p) (hq : ∀ i, mass (B i) / Fintype.card (S i) ≤ p)
    (h d : ℕ) (hd : Fintype.card ι ≤ d) :
    (redraw L).hit (atLeast E h) ω ≤ (d.choose h : ℝ) * p ^ h := by
  have hI : ∀ I ∈ powersetCard h (univ : Finset ι),
      (redraw L).hit (fun ω' => ∀ i ∈ I, E i ω') ω ≤ p ^ h := by
    intro I hI
    rw [fibre_prod L ω e E B hEB I, ← (mem_powersetCard.mp hI).2, ← prod_const]
    exact prod_le_prod₀
      (fun i _ => div_nonneg (mass_nonneg _) (Nat.cast_nonneg _)) (fun i _ => hq i)
  calc (redraw L).hit (atLeast E h) ω
      ≤ ∑ I ∈ powersetCard h (univ : Finset ι), (redraw L).hit (fun ω' => ∀ i ∈ I, E i ω') ω :=
        atLeast_hit_le _ E h ω
    _ ≤ ∑ _I ∈ powersetCard h (univ : Finset ι), p ^ h := sum_le_sum hI
    _ = ((Fintype.card ι).choose h : ℝ) * p ^ h := by
        rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul]
    _ ≤ (d.choose h : ℝ) * p ^ h :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_le_choose h hd))
          (pow_nonneg hp0 h)

/-- The same with the per-child hypothesis as `hit (E i) ω ≤ p`. -/
theorem atLeast_tail_hit (ω : Ω) (e : {ω' // L ω' = L ω} ≃ ∀ i, S i)
    (E : ι → Ω → Prop) (B : ∀ i, S i → Prop)
    (hEB : ∀ i (x : {ω' // L ω' = L ω}), E i x.1 ↔ B i (e x i))
    (p : ℝ) (hp0 : 0 ≤ p) (hq : ∀ i, (redraw L).hit (E i) ω ≤ p)
    (h d : ℕ) (hd : Fintype.card ι ≤ d) :
    (redraw L).hit (atLeast E h) ω ≤ (d.choose h : ℝ) * p ^ h :=
  atLeast_tail L ω e E B hEB p hp0
    (fun i => (child_hit L ω e E B hEB i) ▸ hq i) h d hd

end Tail

/-! ### Every fibre with its own product structure; bridge to `Rare44.rare_count` -/

section AllFibres
variable {Ω β : Type*} [Fintype Ω] (L : Ω → β) {ι : Type*} [Fintype ι]
  {S : Ω → ι → Type*} [∀ ω i, Fintype (S ω i)]

/-- Every start carries a bijection of its fibre with its own product `∀ i, S ω i` (spaces,
bijection and per-child sets may depend on `ω`, hence on the label).  Then the bound of
`atLeast_tail` holds from every start. -/
theorem atLeast_tail_all (e : ∀ ω, {ω' // L ω' = L ω} ≃ ∀ i, S ω i)
    (E : ι → Ω → Prop) (B : ∀ ω i, S ω i → Prop)
    (hEB : ∀ ω i (x : {ω' // L ω' = L ω}), E i x.1 ↔ B ω i (e ω x i))
    (p : ℝ) (hp0 : 0 ≤ p) (hq : ∀ ω i, mass (B ω i) / Fintype.card (S ω i) ≤ p)
    (h d : ℕ) (hd : Fintype.card ι ≤ d) (ω : Ω) :
    (redraw L).hit (atLeast E h) ω ≤ (d.choose h : ℝ) * p ^ h :=
  atLeast_tail L ω (e ω) E (B ω) (hEB ω) p hp0 (hq ω) h d hd

/-- Bridge to `Rare44.rare_count`: `|A_z| ≤ (d choose h) p^h |Ω|`. -/
theorem atLeast_mass (e : ∀ ω, {ω' // L ω' = L ω} ≃ ∀ i, S ω i)
    (E : ι → Ω → Prop) (B : ∀ ω i, S ω i → Prop)
    (hEB : ∀ ω i (x : {ω' // L ω' = L ω}), E i x.1 ↔ B ω i (e ω x i))
    (p : ℝ) (hp0 : 0 ≤ p) (hq : ∀ ω i, mass (B ω i) / Fintype.card (S ω i) ≤ p)
    (h d : ℕ) (hd : Fintype.card ι ≤ d) :
    mass (atLeast E h) ≤ (d.choose h : ℝ) * p ^ h * Fintype.card Ω :=
  Rare44.rare_count (redraw L) (atLeast E h) _
    (atLeast_tail_all L e E B hEB p hp0 hq h d hd)

end AllFibres

end Fibre44

#print axioms Fibre44.redraw
#print axioms Fibre44.redraw_hit
#print axioms Fibre44.redraw_hit_count
#print axioms Fibre44.redraw_hit_congr
#print axioms Fibre44.pi_mass
#print axioms Fibre44.mass_transfer
#print axioms Fibre44.fibre_count
#print axioms Fibre44.size_eq_prod
#print axioms Fibre44.fibre_prod
#print axioms Fibre44.child_hit
#print axioms Fibre44.atLeast_hit_le
#print axioms Fibre44.atLeast_tail
#print axioms Fibre44.atLeast_tail_hit
#print axioms Fibre44.atLeast_tail_all
#print axioms Fibre44.atLeast_mass
