module
public import SecantCommon

@[expose] public section

/-!
# Closing the set of restricted sites

The potential bounds the number of sites that can be added for free.
The argument needs an upper bound on the edge count only up to a cap.
The terminal stage is unrestricted, including in the case of depth one.
-/

open scoped Classical
namespace Flags.Secant.Closure

variable {V : Type*} [Fintype V]
variable {J m cap b : ℕ} {e : Finset V → ℕ} {closed : Finset V → Prop}

/-- The allowance b counts all sites added directly up to the current depth. -/
private def admissible (e : Finset V → ℕ) (cap b : ℕ) (W : Finset V) : Prop :=
  W.card ≤ cap ∧ 4 * W.card ≤ e W + 4*b

omit [Fintype V] in
private lemma small (hs : ∀ W : Finset V, W.card ≤ cap → e W ≤ 2 * W.card)
    {W : Finset V} (hW : admissible e cap b W) : W.card ≤ 2*b := by
  have h1 := hs W hW.1
  have h2 := hW.2
  omega

/-- A largest admissible extension must already be closed. -/
private lemma extend (hs : ∀ W : Finset V, W.card ≤ cap → e W ≤ 2 * W.card)
    (hg : ∀ W : Finset V, ¬ closed W → W.card < cap →
      ∃ x ∉ W, e W + 4 ≤ e (insert x W))
    (hb : 2*b < cap) {D : Finset V} (hD : admissible e cap b D) :
    ∃ W : Finset V, D ⊆ W ∧ admissible e cap b W ∧ closed W := by
  let S := Finset.univ.filter fun W : Finset V => D ⊆ W ∧ admissible e cap b W
  have hm (W : Finset V) : W ∈ S ↔ D ⊆ W ∧ admissible e cap b W := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
  have hS : S.Nonempty := ⟨D,(hm D).mpr ⟨Finset.Subset.refl _,hD⟩⟩
  obtain ⟨W,hW,hmax⟩ := S.exists_max_image Finset.card hS
  obtain ⟨hDW,hA⟩ := (hm W).mp hW
  refine ⟨W,hDW,hA,?_⟩
  by_contra hn
  have hlt := lt_of_le_of_lt (small hs hA) hb
  obtain ⟨x,hx,he⟩ := hg W hn hlt
  have hI : insert x W ∈ S := by
    refine (hm _).mpr ⟨hDW.trans (Finset.subset_insert x W),?_⟩
    unfold admissible
    rw [Finset.card_insert_of_notMem hx]
    have hpot := hA.2
    omega
  have hcard := hmax _ hI
  rw [Finset.card_insert_of_notMem hx] at hcard
  omega

omit [Fintype V] in
private lemma add_ball (he : Monotone e)
    (hs : ∀ W : Finset V, W.card ≤ cap → e W ≤ 2 * W.card)
    {W D : Finset V} (hW : admissible e cap b W) (hD : D.card ≤ m)
    (hb : 2*(b+m) < cap) : admissible e cap (b+m) (W ∪ D) := by
  have hsW := small hs hW
  have hpot := hW.2
  have hUnion := Finset.card_union_le W D
  have hmono : e W ≤ e (W ∪ D) := he Finset.subset_union_left
  unfold admissible
  omega

/-- Construct the sets of free sites used in the backward entropy induction.
The removed set is closed only at nonterminal stages. -/
theorem stages {N : V → Finset V} (hJ : 0 < J) (hm : 0 < m)
    (hN : ∀ x, (N x).card ≤ m) (he : Monotone e) (h0 : closed ∅)
    (hs : ∀ W : Finset V, W.card ≤ 4*m*(J-1) → e W ≤ 2*W.card)
    (hg : ∀ W : Finset V, ¬ closed W → W.card < 4*m*(J-1) →
      ∃ x ∉ W, e (insert x W) ≥ e W + 4) :
    ∃ stage : ℕ → Finset V → Prop, stage 0 Finset.univ ∧
      (∀ j < J, ∀ U, stage j U → closed Uᶜ ∧ Uᶜ.card ≤ 2*m*j) ∧
      (∀ j < J, ∀ U, stage j U → ∀ x ∈ U, ∃ R ⊆ U \ N x, stage (j+1) R) := by
  let stage := fun (j : ℕ) (U : Finset V) =>
    if j < J then closed Uᶜ ∧ admissible e (4*m*(J-1)) (m*j) Uᶜ else True
  refine ⟨stage, ?_, ?_, ?_⟩
  · simp [stage, hJ, h0, admissible]
  · intro j hj U hu
    simp only [stage, ite_eq_left hj] at hu
    exact ⟨hu.1, by rw [Nat.mul_assoc]; exact small hs hu.2⟩
  · intro j hj U hu x _
    by_cases hn : j+1 < J
    · simp only [stage, ite_eq_left hj] at hu
      have hc : 2 * (m*(j+1)) < 4*m*(J-1) := by
        rw [Nat.mul_assoc 4]
        have hle := Nat.mul_le_mul_left m (Nat.le_sub_one_of_lt hn)
        have hpos : 0 < m*(j+1) := Nat.mul_pos hm (Nat.succ_pos j)
        omega
      have hd : admissible e (4*m*(J-1)) (m*(j+1)) (Uᶜ ∪ N x) := by
        rw [Nat.mul_succ] at hc ⊢
        exact add_ball he hs hu.2 (hN x) hc
      obtain ⟨W,hW,hA,hclosed⟩ := extend hs hg hc hd
      refine ⟨Wᶜ, ?_, ?_⟩
      · intro y hy
        have hyW := Finset.mem_compl.mp hy
        rw [Finset.mem_sdiff]
        refine ⟨?_, fun h => hyW (hW (Finset.mem_union_right _ h))⟩
        by_contra h
        exact hyW (hW (Finset.mem_union_left _ (Finset.mem_compl.mpr h)))
      · simpa only [stage, ite_eq_left hn, compl_compl] using And.intro hclosed hA
    · exact ⟨∅,Finset.empty_subset _,by simp [stage, hn]⟩

#print axioms stages
end Flags.Secant.Closure
