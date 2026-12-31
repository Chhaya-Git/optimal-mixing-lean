module
public import Cancel111
public import Mark111

@[expose] public section

/-! Mixed difference formula for a marked letter. No division by
a cell mass or by the probability of a covering event occurs here. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {a : Cell q} {t : Cell q → ℝ}

theorem zero_axis111 (ht : Law t) (f : Cell q → ℝ)
    (h : (∃ g : Fin q → ℝ, ∀ b : Cell q, change111 t b ≠ 0 → f b = g b.1) ∨
         (∃ g : Fin q → ℝ, ∀ b : Cell q, change111 t b ≠ 0 → f b = g b.2)) :
    ∑ b, change111 t b * f b = 0 := by
  rcases h with ⟨g,hg⟩|⟨g,hg⟩
  · have he (b : Cell q) : change111 t b * f b = change111 t b * g b.1 := by
      by_cases h : change111 t b = 0
      · simp [h]
      rw [hg b h]
    simp only [he,Fintype.sum_prod_type,←sum_mul,change_row111 ht,zero_mul,sum_const_zero]
  have he (b : Cell q) : change111 t b * f b = change111 t b * g b.2 := by
    by_cases h : change111 t b = 0
    · simp [h]
    rw [hg b h]
  simp only [he,Fintype.sum_prod_type]
  rw [sum_comm]
  simp only [←sum_mul,change_col111 ht,zero_mul,sum_const_zero]

theorem mixed_word111 (ht : Law t) (hs : ∀ b, 0 < t b → compat a b)
    (z : Fin d → Cell q) (m : ℝ) :
    (∑ b, change111 t b * (if valid a (Fin.cons b z) then m else 0)) =
      ∑ b, change111 t b * (if both111 a b z then m else 0) := by
  by_cases hr : see111 a.1 (fun j => (z j).1)
  · have he (b : Cell q) : ¬ both111 a b z := fun h => (mixed_event111 _ _ _ |>.mp h).2.1 hr
    simp only [ite_eq_right (he _),mul_zero,sum_const_zero]
    refine zero_axis111 ht _ (Or.inr ⟨fun k =>
      if (∀ j, compat a (z j)) ∧ supply111 a.2 k (fun j => (z j).2) then m else 0,?_⟩)
    intro b hb
    have hf : supply111 a.1 b.1 (fun j => (z j).1) := fun k hk => Or.inr (hr k hk)
    simp only [supply_cons111,change_support111 ht hs b hb,hf,true_and]
  by_cases hc : see111 a.2 (fun j => (z j).2)
  · have he (b : Cell q) : ¬ both111 a b z := fun h => (mixed_event111 _ _ _ |>.mp h).2.2 hc
    simp only [ite_eq_right (he _),mul_zero,sum_const_zero]
    refine zero_axis111 ht _ (Or.inl ⟨fun k =>
      if (∀ j, compat a (z j)) ∧ supply111 a.1 k (fun j => (z j).1) then m else 0,?_⟩)
    intro b hb
    have hf : supply111 a.2 b.2 (fun j => (z j).2) := fun k hk => Or.inr (hc k hk)
    simp only [supply_cons111,change_support111 ht hs b hb,hf,true_and,and_true]
  simp only [mixed_event111,hr,hc,not_false_eq_true,and_true]

theorem mixed_chance111 (ht : Law t) (hs : ∀ b, 0 < t b → compat a b)
    (s : Cell q → ℝ) :
    (∑ b, change111 t b * chance (d:=d) (fun z => valid a (Fin.cons b z)) s) =
      ∑ b, change111 t b * chance (d:=d) (both111 a b) s := by
  simp only [chance,wordWeight,mul_sum]
  rw [sum_comm, sum_comm (γ:=Cell q)]
  exact sum_congr rfl fun z _ => mixed_word111 ht hs z _

theorem mixed_mark111 (ht : Law t) (hs : ∀ b, 0 < t b → compat a b)
    (u : ℝ) :
    marked111 (d:=d+1) (valid a) t u =
      ((d:ℝ)+1) * ∑ b, change111 t b * chance (d:=d) (both111 a b) (mix111 t u) := by
  rw [delete_mark111,mixed_chance111 ht hs]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.zero_axis111
#print axioms PaperB.Overlap107.mixed_mark111
