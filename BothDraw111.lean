module
public import BothBound111

@[expose] public section

/-! Compare conditional draws to extra ordinary draws. Every ordinary
draw has mass m from the conditional law. A draw from the remaining
mass may be discarded without improving the chance of coverage. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1600000
variable {q d : ℕ} {t s : Cell q → ℝ} {I J : Finset (Fin q)}

abbrev covChance111 (t : Cell q → ℝ) (n : ℕ) (I J : Finset (Fin q)) :=
  chance (d:=n) (cover111 I J) t

theorem cov_nn111 (ht : Law t) (n : ℕ) (I J : Finset (Fin q)) :
    0 ≤ covChance111 t n I J := by
  refine sum_nonneg fun z _ => ?_
  unfold wordWeight
  split
  · exact prod_nonneg fun _ _ => ht.nn _
  exact le_rfl

private theorem need_cons111 (I : Finset (Fin q)) (a : Fin q) (w : Fin d → Fin q) :
    needs111 I (Fin.cons a w) ↔ needs111 (I.erase a) w := by
  simp only [needs111,Fin.exists_fin_succ,Fin.cons_zero,Fin.cons_succ,mem_erase]
  constructor
  · exact fun h i hi => (h i hi.2).resolve_left (Ne.symm hi.1)
  intro h i hi
  by_cases e : a = i
  · exact Or.inl e
  exact Or.inr (h i ⟨Ne.symm e,hi⟩)

theorem cov_succ111 (t : Cell q → ℝ) (n : ℕ) (I J : Finset (Fin q)) :
    covChance111 t (n+1) I J =
      ∑ a, t a * covChance111 t n (I.erase a.1) (J.erase a.2) := by
  rw [covChance111,chance_cons]
  refine sum_congr rfl fun a _ => ?_
  refine congrArg (fun E => t a * chance (d:=n) E t) ?_
  funext z
  have he (f : Cell q → Fin q) :
      (fun k => f ((Fin.cons a z : Fin (n+1) → Cell q) k)) =
        (Fin.cons (f a) (fun k => f (z k)) : Fin (n+1) → Fin q) := by
    funext k
    cases k using Fin.cases <;> simp
  simp only [cover111,he Prod.fst,he Prod.snd,need_cons111]

theorem cov_drop111 (ht : Law t) (n : ℕ) (I J : Finset (Fin q)) (a : Cell q) :
    covChance111 t n I J ≤ covChance111 t n (I.erase a.1) (J.erase a.2) :=
  chance_mono ht fun _ hz =>
    ⟨fun i hi => hz.1 i (mem_erase.mp hi).2,fun j hj => hz.2 j (mem_erase.mp hj).2⟩

theorem cov_steps111 (ht : Law t) (I J : Finset (Fin q)) :
    Monotone (fun n => covChance111 t n I J) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [cov_succ111]
  calc
    _ = ∑ a, t a * covChance111 t n I J := by rw [←sum_mul,ht.total,one_mul]
    _ ≤ _ := sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
      (cov_drop111 ht n I J a) (ht.nn a)

def success111 (m : ℝ) (n k : ℕ) := 1 - 2^k * (1-m/2)^n

private theorem success_step111 (m : ℝ) (n k : ℕ) :
    success111 m (n+1) (k+1) =
      m * success111 m n k + (1-m) * success111 m n (k+1) := by
  unfold success111
  rw [pow_succ,pow_succ]
  ring

theorem cov_extra111 (ht : Law t) (hs : Law s) {m : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 1)
    (h : ∀ a, m*s a ≤ t a) (I J : Finset (Fin q)) (n k : ℕ) :
    success111 m n k * covChance111 s k I J ≤ covChance111 t n I J := by
  induction n generalizing I J k with
  | zero =>
    have h₂ : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
    unfold success111
    rw [pow_zero,mul_one]
    exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h₂)
      (cov_nn111 hs _ _ _)).trans (cov_nn111 ht _ _ _)
  | succ n ih =>
    cases k with
    | zero =>
      have he : covChance111 s 0 I J = covChance111 t 0 I J := by
        simp [covChance111,chance,wordWeight]
      rw [he]
      exact (mul_le_of_le_one_left (cov_nn111 ht _ _ _)
        (show success111 m (n+1) 0 ≤ 1 from sub_le_self _
          (mul_nonneg (by positivity) (pow_nonneg (by linarith) _)))).trans
        (cov_steps111 ht I J (Nat.zero_le (n+1)))
    | succ k =>
      have hc (a : Cell q) :
          m * s a * (success111 m n k * covChance111 s k (I.erase a.1) (J.erase a.2)) +
          (t a-m*s a) * (success111 m n (k+1)*covChance111 s (k+1) I J) ≤
          t a * covChance111 t n (I.erase a.1) (J.erase a.2) := by
        have h₁ := mul_le_mul_of_nonneg_left (ih (I.erase a.1) (J.erase a.2) k)
          (mul_nonneg hm (hs.nn a))
        have h₂ := mul_le_mul_of_nonneg_left
          ((ih I J (k+1)).trans (cov_drop111 ht n I J a)) (sub_nonneg.mpr (h a))
        linarith only [h₁,h₂]
      have he := sum_le_sum (s:=univ) fun a _ => hc a
      rw [sum_add_distrib,←sum_mul,sum_sub_distrib,←mul_sum,ht.total,hs.total,mul_one] at he
      rw [success_step111,cov_succ111 t]
      refine le_trans (le_of_eq ?_) he
      rw [add_mul,mul_assoc (1-m),mul_assoc m _ (covChance111 s _ _ _)]
      congr 1
      rw [cov_succ111]
      simp_rw [mul_sum]
      exact sum_congr rfl fun a _ => by ring

end PaperB.Overlap107
#print axioms PaperB.Overlap107.cov_succ111
#print axioms PaperB.Overlap107.cov_steps111
#print axioms PaperB.Overlap107.cov_extra111
