module
public import BothDraw111

@[expose] public section

/-! Coverage using only the draws outside the deleted rows and columns.
Discarding draws in the deleted set cannot increase the probability compared
with taking the same number of independent draws from the conditional law. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1600000
variable {q d : ℕ} {t : Cell q → ℝ} {I J A B : Finset (Fin q)}

def clean112 (I J A B : Finset (Fin q)) (z : Fin d → Cell q) :=
  (∀ i ∈ I, ∃ k, (z k).1 = i ∧ (z k).1 ∉ A ∧ (z k).2 ∉ B) ∧
  (∀ j ∈ J, ∃ k, (z k).2 = j ∧ (z k).1 ∉ A ∧ (z k).2 ∉ B)

theorem clean_good112 {a : Cell q} (h : a.1 ∉ A ∧ a.2 ∉ B)
    (I J : Finset (Fin q)) (z : Fin d → Cell q) :
    clean112 I J A B (Fin.cons a z) ↔ clean112 (I.erase a.1) (J.erase a.2) A B z := by
  simp only [clean112,Fin.exists_fin_succ,Fin.cons_zero,Fin.cons_succ,h,not_false_eq_true,and_true,mem_erase]
  constructor
  · rintro ⟨hr,hc⟩
    exact ⟨fun i hi => (hr i hi.2).resolve_left (Ne.symm hi.1),
      fun j hj => (hc j hj.2).resolve_left (Ne.symm hj.1)⟩
  rintro ⟨hr,hc⟩
  constructor
  · intro i hi
    by_cases e : a.1 = i
    · exact Or.inl e
    exact Or.inr (hr i ⟨Ne.symm e,hi⟩)
  intro j hj
  by_cases e : a.2 = j
  · exact Or.inl e
  exact Or.inr (hc j ⟨Ne.symm e,hj⟩)

theorem clean_bad112 {a : Cell q} (h : ¬(a.1 ∉ A ∧ a.2 ∉ B))
    (I J : Finset (Fin q)) (z : Fin d → Cell q) :
    clean112 I J A B (Fin.cons a z) ↔ clean112 I J A B z := by
  simp only [clean112,Fin.exists_fin_succ,Fin.cons_zero,Fin.cons_succ,h,and_false,false_or]

theorem clean_succ112 (t : Cell q → ℝ) (n : ℕ) (I J A B : Finset (Fin q)) :
    chance (d:=n+1) (clean112 I J A B) t =
      ∑ a, t a * (if a.1 ∉ A ∧ a.2 ∉ B then
        chance (d:=n) (clean112 (I.erase a.1) (J.erase a.2) A B) t
      else chance (d:=n) (clean112 I J A B) t) := by
  rw [chance_cons]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : a.1 ∉ A ∧ a.2 ∉ B
  · rw [ite_eq_left h]
    exact congrArg (fun E => t a * chance (d:=n) E t)
      (funext fun z => propext (clean_good112 h I J z))
  rw [ite_eq_right h]
  exact congrArg (fun E => t a * chance (d:=n) E t)
    (funext fun z => propext (clean_bad112 h I J z))

theorem clean_le112 (ht : Law t) (hz : 0 < blockMass111 t A B)
    (d : ℕ) (I J : Finset (Fin q)) :
    chance (d:=d) (clean112 I J A B) t ≤ covChance111 (blockLaw111 t A B) d I J := by
  let s := blockLaw111 t A B
  let m := blockMass111 t A B
  have hs : Law s := block_law111 ht hz
  induction d generalizing I J with
  | zero => simp [covChance111,chance,wordWeight,clean112,cover111,needs111]
  | succ n ih =>
    rw [clean_succ112]
    have h (a : Cell q) :
        t a * (if a.1 ∉ A ∧ a.2 ∉ B then
          chance (d:=n) (clean112 (I.erase a.1) (J.erase a.2) A B) t
        else chance (d:=n) (clean112 I J A B) t) ≤
        m * (s a * covChance111 s n (I.erase a.1) (J.erase a.2)) +
          (t a-m*s a) * covChance111 s (n+1) I J := by
      by_cases ha : a.1 ∉ A ∧ a.2 ∉ B
      · have he : m*s a = t a := by
          dsimp only [m,s,blockLaw111]
          rw [ite_eq_left ha,mul_div_cancel₀ _ hz.ne']
        rw [ite_eq_left ha,←mul_assoc m,he,sub_self,zero_mul,add_zero]
        exact mul_le_mul_of_nonneg_left (ih _ _) (ht.nn _)
      have he : s a = 0 := ite_eq_right ha
      rw [ite_eq_right ha,he,zero_mul,mul_zero,sub_zero,zero_add]
      exact mul_le_mul_of_nonneg_left
        ((ih _ _).trans (cov_steps111 hs I J (Nat.le_succ n))) (ht.nn _)
    refine (sum_le_sum fun a _ => h a).trans_eq ?_
    rw [sum_add_distrib,←mul_sum,←cov_succ111,←sum_mul,sum_sub_distrib,←mul_sum,
      ht.total,hs.total,mul_one]
    change m * covChance111 s (n+1) I J + (1-m)*covChance111 s (n+1) I J =
      covChance111 s (n+1) I J
    ring

end PaperB.Overlap107
#print axioms PaperB.Overlap107.clean_good112
#print axioms PaperB.Overlap107.clean_bad112
#print axioms PaperB.Overlap107.clean_succ112
#print axioms PaperB.Overlap107.clean_le112
