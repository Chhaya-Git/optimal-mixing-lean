module
public import PairL50

@[expose] public section

/-! Use the empirical distribution in each nonempty source row. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 GraphY50 EdgesT50 PoolA50 MatrixA50 ProfileA50 CountA50
namespace LawL50
set_option maxHeartbeats 1600000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {X : Finset (Network V)} {σ : V → C} {i j : C} {d n k t m : ℕ} {ℓ β p s : ℝ} {D : Table C} {a b c u w : ℝ}
open PairL50

def z (D : Table C) (i j : C) : ℝ :=
  if freq D i = 0 then 1/(Fintype.card C:ℝ) else D i j/(freq D i:ℝ)

def cross (D : Table C) (m : ℕ) (i j : C) :=
  (freq D i:ℝ)*freq D j/(2*(m:ℝ))

lemma law (D : Table C) (hq : 0 < Fintype.card C) (i : C) : DrawO50.Law (z D i) := by
  constructor
  · intro j
    unfold z
    split <;> positivity
  by_cases h : freq D i = 0
  · simp [z,h,show (Fintype.card C:ℝ) ≠ 0 by positivity]
  have he : (∑ j, (D i j:ℝ)) = freq D i := by rw [freq,Nat.cast_sum]
  simp only [z,ite_eq_right h,← sum_div,he]
  exact div_self (by positivity)

lemma volume (H : Profile D m) (hm : 0 < m) (i j : C) :
    ((D i j).factorial:ℝ) ≤
      exp (budget m - D i j + (cross D m i j - D i j)) *
        (2*(m:ℝ))^(D i j) * (z D i j ^ D i j * z D j i ^ D j i) := by
  rw [H.sym j i,cross]
  refine PairL50.pair _ _ (ProfileA50.le H i j) (by positivity) (by positivity) (by positivity) ?_
  intro h
  have hi : 0 < freq D i :=
    (Nat.pos_of_ne_zero h).trans_le
      (single_le_sum (f:=D i) (fun _ _ => Nat.zero_le _) (mem_univ j))
  have hj : 0 < freq D j :=
    (Nat.pos_of_ne_zero (by rwa [H.sym j i] : D j i ≠ 0)).trans_le
      (single_le_sum (f:=D j) (fun _ _ => Nat.zero_le _) (mem_univ i))
  exact ⟨by positivity,by positivity,by rw [z,ite_eq_right hi.ne'],
    by rw [z,ite_eq_right hj.ne',H.sym j i]⟩

end LawL50
#print axioms LawL50.law
#print axioms LawL50.volume
