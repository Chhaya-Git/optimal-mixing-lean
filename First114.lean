module
public import Types114
public import Short112
public import SingleBridge112

@[expose] public section

/-! One-colouring profiles. The letter law at a positive source is the
mean over positions. It is supported on the remaining colours and its
mixture over sources is exactly the original vertex distribution. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → ℝ} {P : Fin q → (Fin d → Fin q) → ℝ}

structure OneProfile114 (x : Fin q → ℝ) (P : Fin q → (Fin d → Fin q) → ℝ) : Prop where
  large : 3 ≤ q
  draws : q-1 ≤ d
  centre : Law x
  law : ∀ a, 0 < x a → Law (P a)
  support : ∀ a, 0 < x a → ∀ z, 0 < P a z → validOne114 a z
  reversal : ∀ a b, x a * freq (P a) b = x b * freq (P b) a

def onePhi114 (x : Fin q → ℝ) (P : Fin q → (Fin d → Fin q) → ℝ) :=
  entropy x + (∑ a, x a * entropy (P a)) -
    (d:ℝ)/2 * (entropy x + ∑ a, x a * entropy (freq (P a)))

theorem oneCover114 {p : Fin q → ℝ} (hp : Law p) (hq : 3 ≤ q) (hd : 0 < d)
    (a : Fin q) : chance (d:=d) (validOne114 a) p ≤ Draw84.p d (q-1) := by
  have h := needs_row_bound112 (axis_law112 hp) (univ.erase a) hd
  rw [axis_row112 hp,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
    max_eq_right (by omega)] at h
  exact (chance_mono hp (fun _ hz i hi => hz.2 i (mem_erase.mp hi).1)).trans h

namespace OneProfile114
variable (D : OneProfile114 x P) {a b : Fin q}
include D

theorem len : 0 < d := by
  have := D.large
  have := D.draws
  omega

theorem row (a : Fin q) : ∑ b, x a * freq (P a) b = x a := by
  rw [←mul_sum]
  rcases (D.centre.nn a).eq_or_lt with h|h
  · rw [←h,zero_mul]
  rw [(freq_law (D.law a h) D.len).total,mul_one]

theorem col (b : Fin q) : ∑ a, x a * freq (P a) b = x b :=
  (sum_congr rfl fun a _ => D.reversal a b).trans (D.row b)

theorem cross : (∑ a, x a * ∑ b, freq (P a) b * log (x b)) = -entropy x := by
  simp only [mul_sum,←mul_assoc]
  rw [sum_comm]
  simp_rw [←sum_mul,D.col,entropy,neg_neg]

theorem neighbour (ha : 0 < x a) (hb : 0 < freq (P a) b) : b ≠ a ∧ 0 < x b := by
  obtain ⟨z,hz,i,rfl⟩ := freq_witness hb
  refine ⟨(D.support a ha z hz).1 i,?_⟩
  rcases (D.centre.nn (z i)).eq_or_lt with h|h
  · have he := D.reversal a (z i)
    rw [←h,zero_mul] at he
    exact ((mul_pos ha hb).ne he.symm).elim
  exact h

/-- The unnormalized comparison law avoids any division by 1-x a. -/
theorem single (ha : 0 < x a) :
    0 < 1-x a ∧
    entropy (freq (P a)) + ∑ b, freq (P a) b * log (x b) ≤ log (1-x a) := by
  let w := fun b => if b ≠ a then x b else 0
  have hw (b) : 0 ≤ w b := ite_nonneg (D.centre.nn b) le_rfl
  have hpos (b) (hb : 0 < freq (P a) b) : 0 < w b := by
    obtain ⟨hne,h⟩ := D.neighbour ha hb
    exact h.trans_eq (ite_eq_left hne).symm
  have hs : ∑ b, w b = 1-x a := by
    have he (b) : w b = x b - (if b = a then x b else 0) := by
      by_cases h : b = a <;> simp [w,h]
    simp_rw [he]
    rw [sum_sub_distrib,D.centre.total]
    simp
  have hf := freq_law (D.law a ha) D.len
  have he (b) : freq (P a) b * log (w b) = freq (P a) b * log (x b) := by
    rcases (hf.nn b).eq_or_lt with h|h
    · rw [←h,zero_mul,zero_mul]
    rw [show w b = x b from ite_eq_left (D.neighbour ha h).1]
  have hg := gibbs hf hw hpos
  simp_rw [he,hs] at hg
  exact ⟨(positive_sum hf hw hpos).trans_eq hs,hg⟩

theorem word (ha : 0 < x a) :
    entropy (P a) - (d:ℝ)*entropy (freq (P a)) ≤ log (Draw84.p d (q-1)) := by
  have hf := freq_law (D.law a ha) D.len
  obtain ⟨hp,he⟩ := word_entropy D.len (D.law a ha) (D.support a ha) hf (fun _ h => h)
  unfold entropy at he ⊢
  rw [mul_neg,sub_neg_eq_add]
  exact he.trans (log_le_log hp (oneCover114 hf D.large D.len a))

end OneProfile114
end PaperB.Overlap107
#print axioms PaperB.Overlap107.oneCover114
#print axioms PaperB.Overlap107.OneProfile114.cross
#print axioms PaperB.Overlap107.OneProfile114.single
#print axioms PaperB.Overlap107.OneProfile114.word
