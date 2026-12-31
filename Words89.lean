module
public import Marked87
public import DrawO50

@[expose] public section

noncomputable section
namespace PaperB.Penalty87
open Finset

variable {α : Type*}

/-- The flag is true precisely on the flexible outcome of a letter. -/
def markedProb (p u : α → ℝ) (x : α × Bool) : ℝ :=
  if x.2 then u x.1 else p x.1 - u x.1

theorem markedProb_law [Fintype α] {p u : α → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hv : ∀ i, u i ≤ p i) (hs : ∑ i, p i = 1) :
    DrawO50.Law (markedProb p u) := by
  constructor
  · rintro ⟨i, b⟩
    cases b
    · exact sub_nonneg.mpr (hv i)
    · exact hu i
  · rw [Fintype.sum_prod_type, ← hs]
    apply sum_congr rfl
    intro i _
    simp [markedProb]

variable [DecidableEq α] {d : ℕ}

/-- Add to N the count of each letter, irrespective of its flag. -/
def wordTotal (N : α → ℕ) (w : Fin d → α × Bool) (i : α) : ℕ :=
  N i + ∑ x, if (w x).1 = i then 1 else 0

/-- Add to M the count of flexible occurrences of each letter. -/
def wordFlexible (M : α → ℕ) (w : Fin d → α × Bool) (i : α) : ℕ :=
  M i + ∑ x, if (w x).1 = i ∧ (w x).2 = true then 1 else 0

private lemma total_cons (N : α → ℕ) (a : α × Bool) (w : Fin d → α × Bool) :
    wordTotal N (Fin.consEquiv (n := d) (fun _ => α × Bool) (a, w)) =
      wordTotal (addLetter N a.1) w := by
  funext i
  rw [wordTotal, wordTotal, Fin.sum_univ_succ]
  by_cases hi : a.1 = i
  · subst i
    simp [Fin.consEquiv_apply, addLetter_self, Nat.add_assoc]
  · simp [Fin.consEquiv_apply, hi, addLetter_ne N hi]

private lemma flexible_cons (M : α → ℕ) (a : α × Bool) (w : Fin d → α × Bool) :
    wordFlexible M (Fin.consEquiv (n := d) (fun _ => α × Bool) (a, w)) =
      wordFlexible (if a.2 then addLetter M a.1 else M) w := by
  funext i
  rw [wordFlexible, wordFlexible, Fin.sum_univ_succ]
  rcases a with ⟨j, b⟩
  cases b
  · simp [Fin.consEquiv_apply]
  · by_cases hi : j = i
    · subst i
      simp [Fin.consEquiv_apply, addLetter_self, Nat.add_assoc]
    · simp [Fin.consEquiv_apply, hi, addLetter_ne M hi]

-- Align the finite word enumeration with the instance inferred for Fin d.
private lemma word_sum {β : Type*} [Fintype β] (q : β → ℝ) (f : (Fin d → β) → ℝ) :
    DrawO50.E q f = ∑ r, DrawO50.weight q r * f r := by
  unfold DrawO50.E
  congr 2
  exact Subsingleton.elim _ _

private lemma word_succ {β : Type*} [Fintype β] (q : β → ℝ) (f : (Fin (d+1) → β) → ℝ) :
    DrawO50.E q f = ∑ a, q a * DrawO50.E q
      (fun w => f (Fin.consEquiv (n := d) (fun _ => β) (a, w))) := by
  simp only [word_sum, DrawO50.weight]
  rw [← Equiv.sum_comp (Fin.consEquiv (n := d) (fun _ => β)), Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro w _
  simp [Fin.prod_univ_succ, Fin.consEquiv_apply, mul_assoc]

/-- The recursive marked expectation is the independent word expectation
with the initial counts increased by the two explicit occurrence counts. -/
theorem marked_eq_word [Fintype α] (p u : α → ℝ) (d : ℕ)
    (F : (α → ℕ) → (α → ℕ) → ℝ) (N M : α → ℕ) :
    marked p u d F N M = DrawO50.E (markedProb p u)
      (fun w : Fin d → α × Bool => F (wordTotal N w) (wordFlexible M w)) := by
  induction d generalizing N M with
  | zero =>
    have hN (w : Fin 0 → α × Bool) : wordTotal N w = N := by funext i; simp [wordTotal]
    have hM (w : Fin 0 → α × Bool) : wordFlexible M w = M := by funext i; simp [wordFlexible]
    simp [marked, DrawO50.E, DrawO50.weight, hN, hM]
  | succ d ih =>
    rw [marked, word_succ, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    simp only [Fintype.sum_bool, total_cons, flexible_cons, markedProb, Bool.false_eq_true,
      ite_false, ite_true, ih]
    ring

end PaperB.Penalty87

#print axioms PaperB.Penalty87.markedProb_law
#print axioms PaperB.Penalty87.marked_eq_word
