module
public import Geometry50Replay

@[expose] public section

/-! One- and two-coordinate marginals in a fixed-size sample without replacement. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 EdgesT50 GraphY50 DegreeY50 SliceY50 EnsembleY50 CountY50
namespace HyperN50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {D F : Links V} {G : Network V}
  {T A B : Finset V} {a b g x y z w v : V} {d n k t m : ℕ} {ℓ p u r : ℝ}

variable {I : Type*} {S : Finset I} {i j : I}

lemma selected (S T : Finset I) (h : T ⊆ S) (hm : T.card ≤ m) :
    (∑ D ∈ S.powersetCard m, ind (T ⊆ D)) =
      (((S.card-T.card).choose (m-T.card)):ℝ) := by
  rw [← card_filter_powersetCard_subset T S m h hm]
  conv_rhs => rw [← mul_one (((S.powersetCard m).filter (T ⊆ ·)).card:ℝ),
    ← nsmul_eq_mul,← sum_const]
  rw [sum_filter]
  exact sum_congr rfl fun D _ => by by_cases hD : T ⊆ D <;> simp [ind,hD]

lemma first (hi : i ∈ S) (hm : 1 ≤ m) :
    (∑ D ∈ S.powersetCard m, ind (i ∈ D)) =
      (S.powersetCard m).card * ((m:ℝ)/S.card) := by
  have hs := selected S {i} (singleton_subset_iff.mpr hi) (by simpa)
  simp only [singleton_subset_iff,card_singleton] at hs
  have hp := card_pos.mpr (show S.Nonempty from ⟨i,hi⟩)
  rw [hs,card_powersetCard,← mul_div_assoc,eq_div_iff (by positivity : (S.card:ℝ) ≠ 0)]
  have ht := Nat.choose_mul (n:=S.card) hm
  rw [Nat.choose_one_right,Nat.choose_one_right] at ht
  rw [mul_comm]
  exact_mod_cast ht.symm

lemma second (hi : i ∈ S) (hj : j ∈ S) (hn : i ≠ j) (hm : 2 ≤ m) (hk : m ≤ S.card) :
    (∑ D ∈ S.powersetCard m, ind (i ∈ D)*ind (j ∈ D)) ≤
      (S.powersetCard m).card * ((m:ℝ)/S.card)^2 := by
  have ht : ({i,j}:Finset I).card = 2 := by simp [hn]
  have hu := selected S {i,j} (by simp [insert_subset_iff,hi,hj]) (ht.le.trans hm)
  rw [ht] at hu
  simp only [insert_subset_iff,singleton_subset_iff,Fibre44.ind_and] at hu
  have hs : 1 < S.card := by omega
  have hp : 0 < (S.card:ℝ) := by positivity
  have hq : 0 < (((S.card-1:ℕ)):ℝ) := by exact_mod_cast (show 0 < S.card-1 by omega)
  have he := Nat.choose_mul (n:=S.card-1) (show 1 ≤ m-1 by omega)
  rw [Nat.choose_one_right,Nat.choose_one_right,Nat.sub_sub,Nat.sub_sub] at he
  have h₁ := Nat.choose_mul (n:=S.card) (show 1 ≤ m by omega)
  rw [Nat.choose_one_right,Nat.choose_one_right] at h₁
  have hl : ((m-1:ℕ):ℝ) / ((S.card-1:ℕ):ℝ) ≤ (m:ℝ)/S.card := by
    rw [div_le_div_iff₀ hq hp,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    push_cast
    linarith [show (m:ℝ) ≤ S.card by exact_mod_cast hk]
  have hh : (((S.card-2).choose (m-2)):ℝ) =
      (((S.card-1).choose (m-1)):ℝ) * (((m-1:ℕ):ℝ)/((S.card-1:ℕ):ℝ)) := by
    rw [← mul_div_assoc,eq_div_iff hq.ne',mul_comm]
    exact_mod_cast he.symm
  have hh' : (((S.card-1).choose (m-1)):ℝ) =
      (S.card.choose m:ℝ) * ((m:ℝ)/S.card) := by
    rw [← mul_div_assoc,eq_div_iff hp.ne',mul_comm]
    exact_mod_cast h₁.symm
  rw [hu,hh,hh',card_powersetCard,pow_two,← mul_assoc]
  exact mul_le_mul_of_nonneg_left hl (by positivity)

end HyperN50
#print axioms HyperN50.first
#print axioms HyperN50.second
