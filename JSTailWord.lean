module
public import JSCoreSaving

@[expose] public section

/-! Independent labels and independent early/late bits for one class.
True means early. A vertex is vulnerable when some colour other than its
own occurs on none of its late stubs. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107.JSTail
open Real Finset JSCore
set_option maxHeartbeats 1100000

variable {A V : Type} [Fintype A] [Fintype V] {q d : ℕ} {a : ℝ}

def mass (p : A → ℝ) (E : A → Prop) : ℝ := ∑ x, if E x then p x else 0

theorem mass_nn {p : A → ℝ} (h : Law p) (E : A → Prop) : 0 ≤ mass p E :=
  sum_nonneg fun x _ => ite_nonneg (h.nn x) le_rfl

/-- Union bound for any finite family, including empty families. -/
theorem union_mass {p : A → ℝ} (h : Law p) (E : V → A → Prop) :
    mass p (fun x => ∃ i, E i x) ≤ ∑ i, mass p (E i) := by
  unfold mass
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun i x => if E i x then p x else 0)]
  refine sum_le_sum fun x _ => ?_
  have hn (i : V) (_ : i ∈ univ) : 0 ≤ if E i x then p x else 0 :=
    ite_nonneg (h.nn x) le_rfl
  split
  · rename_i he
    obtain ⟨i,hi⟩ := he
    simpa only [ite_eq_left hi] using single_le_sum hn (mem_univ i)
  exact sum_nonneg hn

theorem iid_law [DecidableEq V] {p : A → ℝ} (hp : Law p) : Law (iid118 (V:=V) p) := by
  refine ⟨fun w => prod_nonneg (fun _ _ => hp.nn _),?_⟩
  unfold iid118
  rw [←Fintype.prod_sum (fun _ : V => p)]
  exact prod_eq_one fun _ _ => hp.total

theorem missing [DecidableEq V] {p : A → ℝ} (h : Law p) (b : A) :
    mass (iid118 (V:=V) p) (fun w => ∀ v, w v ≠ b) = (1-p b)^(Fintype.card V) := by
  let f := fun x => if x ≠ b then p x else 0
  have hf : (∑ x, f x) = 1-p b := by
    have he : (∑ x, f x) + p b = 1 := by
      rw [←h.total,←add_sum_erase _ f (mem_univ b),
        ←add_sum_erase _ p (mem_univ b)]
      rw [show f b = 0 by simp [f],zero_add,add_comm]
      refine congrArg (p b + ·) (sum_congr rfl fun x hx => ?_)
      exact ite_eq_left (mem_erase.mp hx).1
    linarith
  unfold mass
  have hw (w : V → A) :
      (@ite ℝ (∀ v, w v ≠ b) (Classical.propDecidable _) (iid118 p w) 0) = ∏ v, f (w v) := by
    by_cases h' : ∀ v, w v ≠ b
    · rw [ite_eq_left h']
      exact prod_congr rfl fun v _ => (ite_eq_left (h' v)).symm
    rw [ite_eq_right h']
    push Not at h'
    obtain ⟨v,hv⟩ := h'
    exact (prod_eq_zero (mem_univ v) (show f (w v) = 0 by simp [f,hv])).symm
  refine Eq.trans (sum_congr rfl fun w _ => hw w) ?_
  rw [←Fintype.prod_sum (fun _ : V => f)]
  simp only [hf,prod_const,card_univ]

def marked (a : ℝ) (p : Fin q → ℝ) (b : Fin q × Bool) : ℝ :=
  p b.1 * (if b.2 then 3*a else 1-3*a)

theorem marked_law {p : Fin q → ℝ} (hp : Law p) (ha : 0 ≤ a) (hu : 3*a ≤ 1) :
    Law (marked a p) := by
  refine ⟨fun b => mul_nonneg (hp.nn b.1)
    (ite_nonneg (by positivity) (sub_nonneg.mpr hu)),?_⟩
  rw [Fintype.sum_prod_type]
  refine Eq.trans (sum_congr rfl fun i _ => ?_) hp.total
  simp [marked]
  ring

abbrev Word (q d : ℕ) := Fin d → Fin q × Bool

def vulnerable (i : Fin q) (w : Word q d) : Prop :=
  ∃ j, j ≠ i ∧ ∀ b, w b ≠ (j,false)

theorem union_word {p : Fin q × Bool → ℝ} (hp : Law p) (i : Fin q) {u : ℝ}
    (hu : 0 ≤ u) (hj : ∀ j, j ≠ i → (1-p (j,false))^d ≤ u) :
    mass (iid118 (V:=Fin d) p) (vulnerable i) ≤ q*u := by
  let E := fun j (w : Word q d) => j ≠ i ∧ ∀ b, w b ≠ (j,false)
  apply (union_mass (iid_law hp) E).trans
  have hr (j : Fin q) : mass (iid118 p) (E j) ≤ u := by
    by_cases he : j = i
    · simpa [mass,E,he] using hu
    have H : E j = fun w => ∀ b, w b ≠ (j,false) := by funext w; simp [E,he]
    rw [H,missing hp,Fintype.card_fin]
    exact hj j he
  exact (sum_le_sum fun j _ => hr j).trans_eq (by simp)

end PaperB.Overlap107.JSTail
#print axioms PaperB.Overlap107.JSTail.mass_nn
#print axioms PaperB.Overlap107.JSTail.union_mass
#print axioms PaperB.Overlap107.JSTail.iid_law
#print axioms PaperB.Overlap107.JSTail.missing
#print axioms PaperB.Overlap107.JSTail.marked_law
#print axioms PaperB.Overlap107.JSTail.union_word
