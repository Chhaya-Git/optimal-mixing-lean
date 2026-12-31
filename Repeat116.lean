module
public import RepeatDelete116
public import Transition116

@[expose] public section

/-! Under the uniform valid-word distribution at j, condition on i at
position u and inspect k at any other position v. This gives the
transition from (i,j) to (j,k), including when d = q - 1. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Draw84
set_option maxHeartbeats 1500000
variable {q d : ℕ} {j i k l : Fin q} {u v : Fin d}

def firstChance116 (j i : Fin q) (u : Fin d) :=
  firstCount116 j i u / ((univ.filter fun z : Fin d → Fin q => validOne114 j z).card:ℝ)

def secondChance116 (j i k : Fin q) (u v : Fin d) :=
  bothCount116 j i k u v / firstCount116 j i u

theorem first_chance116 (hq : 3 ≤ q) (hd : q-1 ≤ d) (hi : i ≠ j) (u : Fin d) :
    firstChance116 j i u = 1/((q:ℝ)-1) := by
  have hQ : 0 < (q:ℝ)-1 := by linarith only [size (balanced_flat114 hq)]
  have hp := p_pos (by omega) hd
  rw [firstChance116,first_count116 hq hi,card_one114 hq]
  field_simp

theorem repeat_ratio116 (hq : 3 ≤ q) (hd : q-1 ≤ d) (hi : i ≠ j) (hne : u ≠ v) :
    secondChance116 j i i u v = p (d-1) (q-1) / ( ((q:ℝ)-1) * p d (q-1)) := by
  have hQ : 0 < (q:ℝ)-1 := by linarith only [size (balanced_flat114 hq)]
  have hp := p_pos (by omega) hd
  have he : ((q:ℝ)-1)^d = ((q:ℝ)-1)^(d-1)*((q:ℝ)-1) := by
    rw [←pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ d)]
  rw [secondChance116,repeat_count116 hq hi hne,first_count116 hq hi,he]
  field_simp

theorem repeat_jump116 (hq : 3 ≤ q) (hd : q-1 ≤ d) (hi : i ≠ j) (hne : u ≠ v) :
    secondChance116 j i i u v = base116 q (theta116 d (q-1)) + theta116 d (q-1) := by
  have hQ : 0 < (q:ℝ)-1 := by linarith only [size (balanced_flat114 hq)]
  have hQ' : 0 < (q:ℝ)-1-1 := by linarith only [size (balanced_flat114 hq)]
  have hp := p_pos (by omega) hd
  rw [repeat_ratio116 hq hd hi hne,base116,theta116,
    Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one]
  field_simp
  ring

theorem second_sum116 (hq : 3 ≤ q) (hd : q-1 ≤ d) (hi : i ≠ j) (u v : Fin d) :
    ∑ k ∈ univ.erase j, secondChance116 j i k u v = 1 := by
  unfold secondChance116
  rw [←sum_div,both_sum116,div_self (first_pos116 hq hd hi u).ne']

theorem distinct_chance116 (hq : 3 ≤ q) (hd : q-1 ≤ d) (hi : i ≠ j)
    (hk : k ≠ j) (hki : k ≠ i) (hne : u ≠ v) :
    secondChance116 j i k u v = base116 q (theta116 d (q-1)) := by
  have hQ : 0 < (q:ℝ)-1 := by linarith only [size (balanced_flat114 hq)]
  have hQ' : 0 < (q:ℝ)-1-1 := by linarith only [size (balanced_flat114 hq)]
  have he (l : Fin q) (hl : l ∈ (univ.erase j).erase i) :
      secondChance116 j i l u v = secondChance116 j i k u v := by
    obtain ⟨hl',hl''⟩ := mem_erase.mp hl
    rw [secondChance116,secondChance116,both_symm116 u v (mem_erase.mp hl'').1 hk hl' hki]
  have hu : i ∈ univ.erase j := mem_erase.mpr ⟨hi,mem_univ _⟩
  have hs := second_sum116 hq hd hi u v
  rw [←sum_erase_add _ _ hu,sum_congr rfl he,sum_const,nsmul_eq_mul,card_erase_of_mem hu,
    card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,Nat.cast_sub (by omega : 1 ≤ q-1),
    Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one,repeat_jump116 hq hd hi hne] at hs
  have ht : ((q:ℝ)-1) * base116 q (theta116 d (q-1)) = 1-theta116 d (q-1) := by
    rw [base116,mul_div_cancel₀ _ hQ.ne']
  apply mul_left_cancel₀ hQ'.ne'
  linarith only [ht,hs]

theorem second_jump116 (hq : 3 ≤ q) (hd : q-1 ≤ d) (hi : i ≠ j)
    (hk : k ≠ j) (hne : u ≠ v) :
    secondChance116 j i k u v = jump116 (theta116 d (q-1)) i k := by
  by_cases h : k = i
  · subst k
    rw [jump116,ite_eq_left rfl,repeat_jump116 hq hd hi hne]
  rw [jump116,ite_eq_right h,add_zero,distinct_chance116 hq hd hi hk h hne]

theorem second_chance116 (hq : 3 ≤ q) (hd : q-1 ≤ d) (hi : i ≠ j)
    (hk : k ≠ j) (hne : u ≠ v) :
    secondChance116 j i k u v =
      (1-theta116 d (q-1))/((q:ℝ)-1) + if i = k then theta116 d (q-1) else 0 := by
  simp only [second_jump116 hq hd hi hk hne,jump116,base116,eq_comm (a:=k) (b:=i)]

theorem second_transition116 (hq : 3 ≤ q) (hd : q-1 ≤ d) (hi : i ≠ j)
    (k : Fin q) (hne : u ≠ v) :
    secondChance116 j i k u v = trans116 q (theta116 d (q-1)) (i,j) (j,k) := by
  by_cases hk : k = j
  · subst k
    have he : bothCount116 j i j u v = 0 := by
      rw [bothCount116,←sum_boole]
      refine sum_eq_zero fun z _ => ite_eq_right (fun h => h.1.1 v h.2.2)
    simp [secondChance116,he,trans116]
  rw [edge116 _ hi hk,second_jump116 hq hd hi hk hne]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.first_chance116
#print axioms PaperB.Overlap107.repeat_ratio116
#print axioms PaperB.Overlap107.repeat_jump116
#print axioms PaperB.Overlap107.second_sum116
#print axioms PaperB.Overlap107.second_jump116
#print axioms PaperB.Overlap107.second_chance116
#print axioms PaperB.Overlap107.second_transition116
