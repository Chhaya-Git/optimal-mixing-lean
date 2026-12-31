module
public import SecantCommon

@[expose] public section

/-!
# Entropy on the kernel of the free generator

A function constant on each fibre of a labelling has entropy bounded by
the maximum surprise of a label times its squared norm. All weights are
those of the ambient space. Only realised labels need a lower mass bound.
-/

noncomputable section
open Real
namespace Flags.Secant
variable {Ω T : Type*} [Fintype Ω] {p f : Ω → ℝ} {L : ℝ}

/-- Inside a fibre the value at a single point is shared by its entire mass. -/
lemma mass_of_label_floor [DecidableEq T] (hp : ∀ i, 0 < p i) (l : Ω → T)
    (hfloor : ∀ i, exp (-L) ≤ ∑ j, if l i = l j then p j else 0)
    (hconst : ∀ i j, l i = l j → f i = f j) (i : Ω) :
    exp (-L) * (f i)^2 ≤ mass p f := by
  apply (mul_le_mul_of_nonneg_right (hfloor i) (sq_nonneg (f i))).trans
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : l i = l j
  · rw [ite_eq_left h, hconst i j h]
  · rw [ite_eq_right h, zero_mul]
    exact mul_nonneg (hp j).le (sq_nonneg _)

/-- The labels can belong to an arbitrary type, including an infinite one. -/
theorem entropy_of_label_floor [DecidableEq T] (hp : ∀ i, 0 < p i) (l : Ω → T)
    (hfloor : ∀ i, exp (-L) ≤ ∑ j, if l i = l j then p j else 0)
    (hconst : ∀ i j, l i = l j → f i = f j) :
    entropy p f ≤ L * mass p f := by
  unfold entropy mass
  rw [ent_eq_dual hp (fun i => sq_nonneg (f i))]
  change _ ≤ L * ∑ i, p i * (f i)^2
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm L, mul_comm L]
  refine mul_le_mul_of_nonneg_left ?_ (hp i).le
  rcases (sq_nonneg (f i)).eq_or_lt with h | h
  · simp only [← h, zero_mul, le_refl]
  have hm : 0 < mass p f := tot_pos hp (fun j => sq_nonneg (f j)) i h
  have hi := mass_of_label_floor hp l hfloor hconst i
  rw [exp_neg, inv_mul_le_iff₀ (exp_pos L)] at hi
  exact mul_le_mul_of_nonneg_left
    ((log_le_iff_le_exp (div_pos h hm)).2 ((div_le_iff₀ hm).2 hi)) h.le

omit [Fintype Ω] in
/-- Constancy propagates along paths of any finite length. Even directed
edges suffice, provided the indicated pairs are reachable. -/
lemma eq_of_reachable {edge : Ω → Ω → Prop}
    (hconst : ∀ i j, edge i j → f i = f j) {i j : Ω}
    (h : Relation.ReflTransGen edge i j) : f i = f j := by
  induction h with
  | refl => rfl
  | tail _ he ih => exact ih.trans (hconst _ _ he)

theorem entropy_of_reachable [DecidableEq T] (hp : ∀ i, 0 < p i) (l : Ω → T)
    (hfloor : ∀ i, exp (-L) ≤ ∑ j, if l i = l j then p j else 0)
    {edge : Ω → Ω → Prop} (hconst : ∀ i j, edge i j → f i = f j)
    (hconn : ∀ i j, l i = l j → Relation.ReflTransGen edge i j) :
    entropy p f ≤ L * mass p f :=
  entropy_of_label_floor hp l hfloor fun i j h => eq_of_reachable hconst (hconn i j h)

/-- At the terminal stage take singleton fibres. No connectivity is needed. -/
theorem entropy_of_atom_floor (hp : ∀ i, 0 < p i) (hfloor : ∀ i, exp (-L) ≤ p i)
    (f : Ω → ℝ) : entropy p f ≤ L * mass p f := by
  classical
  apply entropy_of_label_floor hp id
  · intro i
    simpa only [id, Finset.sum_ite_eq, Finset.mem_univ, ite_true] using hfloor i
  · exact fun _ _ h => congrArg f h

#print axioms entropy_of_label_floor
#print axioms entropy_of_reachable
#print axioms entropy_of_atom_floor
end Flags.Secant
