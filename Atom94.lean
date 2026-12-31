module
public import Agree94
public import Interpret94

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Rare44
variable {V C : Type*} [Fintype C]

/-- The mass of a specified endpoint, for arbitrary independent draws
on a list of distinct sites. -/
theorem atom (q : V → Coupon.Draw C) (ys : List V) (s t : V → C) (hd : ys.Nodup) :
    average q (fun u => ind (u = t)) ys s =
      ind (∀ z ∉ ys, s z = t z) * ∏ y ∈ ys.toFinset, (q y).p (t y) := by
  induction ys generalizing s with
  | nil =>
    simp only [average,List.toFinset_nil,prod_empty,mul_one]
    congr 1
    exact propext ⟨fun h _ _ => congrFun h _, fun h => funext fun z => h z (by simp)⟩
  | cons y ys ih =>
    obtain ⟨hy,hnd⟩ := List.nodup_cons.mp hd
    have he (i : C) : (∀ z ∉ ys, Function.update s y i z = t z) ↔
        i = t y ∧ ∀ z ∉ (y :: ys), s z = t z := by
      constructor
      · intro h
        refine ⟨by simpa using h y hy,?_⟩
        intro z hz
        simp only [List.mem_cons,not_or] at hz
        simpa only [Function.update_of_ne hz.1] using h z hz.2
      · rintro ⟨hi,h⟩ z hz
        by_cases hzy : z = y
        · subst z; simpa using hi
        · rw [Function.update_of_ne hzy]
          exact h z (by simp [hzy,hz])
    rw [average,List.toFinset_cons,prod_insert (by simpa using hy),sum_eq_single (t y)]
    · rw [ih _ hnd,propext (he _),eq_self_iff_true,true_and]
      ring
    · intro i _ hi
      rw [ih _ hnd,propext (he i)]
      simp [ind,hi]
    · simp

/-- Every statistic can be recovered from these endpoint masses. -/
theorem avg_atoms [Fintype V] (q : V → Coupon.Draw C) (ys : List V) (s : V → C)
    (f : (V → C) → ℝ) :
    average q f ys s =
      ∑ t : V → C, average q (fun u => ind (u = t)) ys s * f t := by
  induction ys generalizing s with
  | nil => simp [average,ind]
  | cons y ys ih =>
    simp only [average,sum_mul]
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun t i =>
      (q y).p i * average q (fun u => ind (u = t)) ys (Function.update s y i) * f t)]
    apply sum_congr rfl
    intro i _
    rw [ih,mul_sum]
    exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

end PaperB.Redraw93
#print axioms PaperB.Redraw93.atom
#print axioms PaperB.Redraw93.avg_atoms
