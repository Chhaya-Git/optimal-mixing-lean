module
public import Theta116
public import OneProduct114

@[expose] public section

/-! Counting valid words with prescribed letters at labelled positions.
Relabelling fixes the excluded name j, and for the second position
also fixes the first observed name i. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Draw84
set_option maxHeartbeats 1500000
variable {q d : ℕ} {j i k l : Fin q} {u v : Fin d}

def firstCount116 (j i : Fin q) (u : Fin d) : ℝ :=
  ((univ.filter fun z : Fin d → Fin q => validOne114 j z ∧ z u = i).card:ℝ)

def bothCount116 (j i k : Fin q) (u v : Fin d) : ℝ :=
  ((univ.filter fun z : Fin d → Fin q =>
    validOne114 j z ∧ z u = i ∧ z v = k).card:ℝ)

theorem valid_letters116 (σ : Equiv.Perm (Fin q)) (hj : σ j = j) (z : Fin d → Fin q) :
    validOne114 j (σ ∘ z) ↔ validOne114 j z := by
  have hn (a : Fin q) : σ a ≠ j ↔ a ≠ j := by rw [←hj,σ.injective.ne_iff,hj]
  refine and_congr (forall_congr' fun n => hn (z n)) ?_
  constructor
  · intro h a ha
    obtain ⟨n,he⟩ := h (σ a) ((hn a).mpr ha)
    exact ⟨n,σ.injective he⟩
  intro h a ha
  obtain ⟨n,he⟩ := h (σ.symm a) (fun he => ha
    ((σ.apply_symm_apply a).symm.trans ((congrArg σ he).trans hj)))
  exact ⟨n,(congrArg σ he).trans (σ.apply_symm_apply a)⟩

theorem first_symm116 (u : Fin d) (hi : i ≠ j) (hk : k ≠ j) :
    firstCount116 j i u = firstCount116 j k u := by
  let σ := Equiv.swap i k
  let e : Equiv.Perm (Fin d → Fin q) := Equiv.arrowCongr (Equiv.refl _) σ
  have hj : σ j = j := Equiv.swap_apply_of_ne_of_ne hi.symm hk.symm
  have hik : σ i = k := Equiv.swap_apply_left _ _
  rw [firstCount116,firstCount116,←sum_boole,←sum_boole]
  refine Fintype.sum_equiv e _ _ fun z => ?_
  have hv : validOne114 j (e z) ↔ validOne114 j z := valid_letters116 σ hj z
  have hu : e z u = k ↔ z u = i := by rw [←hik]; exact σ.injective.eq_iff
  simp only [hv,hu]

theorem both_symm116 (u v : Fin d) (hk : k ≠ j) (hl : l ≠ j)
    (hk' : k ≠ i) (hl' : l ≠ i) :
    bothCount116 j i k u v = bothCount116 j i l u v := by
  let σ := Equiv.swap k l
  let e : Equiv.Perm (Fin d → Fin q) := Equiv.arrowCongr (Equiv.refl _) σ
  have hj : σ j = j := Equiv.swap_apply_of_ne_of_ne hk.symm hl.symm
  have hi : σ i = i := Equiv.swap_apply_of_ne_of_ne hk'.symm hl'.symm
  have hkl : σ k = l := Equiv.swap_apply_left _ _
  rw [bothCount116,bothCount116,←sum_boole,←sum_boole]
  refine Fintype.sum_equiv e _ _ fun z => ?_
  have hz : validOne114 j (e z) ↔ validOne114 j z := valid_letters116 σ hj z
  have hu : e z u = i ↔ z u = i := by
    change σ (z u) = i ↔ z u = i
    rw [←hi,σ.injective.eq_iff,hi]
  have hv : e z v = l ↔ z v = k := by rw [←hkl]; exact σ.injective.eq_iff
  simp only [hz,hu,hv]

theorem first_sum116 (j : Fin q) (u : Fin d) :
    (∑ i ∈ univ.erase j, firstCount116 j i u) =
      ((univ.filter fun z : Fin d → Fin q => validOne114 j z).card:ℝ) := by
  simp only [firstCount116,←sum_boole]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : validOne114 j z
  · simp [h,h.1 u]
  simp [h]

theorem both_sum116 (j i : Fin q) (u v : Fin d) :
    (∑ k ∈ univ.erase j, bothCount116 j i k u v) = firstCount116 j i u := by
  simp only [bothCount116,firstCount116,←sum_boole]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : validOne114 j z
  · by_cases hi : z u = i <;> simp [h,h.1 v,hi]
  simp [h]

theorem first_count116 (hq : 3 ≤ q) (hi : i ≠ j) (u : Fin d) :
    firstCount116 j i u = (((q:ℝ)-1)^d * p d (q-1))/((q:ℝ)-1) := by
  have hQ : 0 < (q:ℝ)-1 := by linarith only [size (balanced_flat114 hq)]
  have hs := first_sum116 j u
  have he (k : Fin q) (hk : k ∈ univ.erase j) :=
    first_symm116 u (mem_erase.mp hk).1 hi
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),
    card_univ,Fintype.card_fin,Nat.cast_sub (by omega),Nat.cast_one,card_one114 hq] at hs
  rw [eq_div_iff hQ.ne',mul_comm]
  exact hs

theorem first_pos116 (hq : 3 ≤ q) (hd : q-1 ≤ d) (hi : i ≠ j) (u : Fin d) :
    0 < firstCount116 j i u := by
  have hQ : 0 < (q:ℝ)-1 := by linarith only [size (balanced_flat114 hq)]
  have hp := p_pos (by omega) hd
  rw [first_count116 hq hi]
  positivity

end PaperB.Overlap107
#print axioms PaperB.Overlap107.first_count116
#print axioms PaperB.Overlap107.first_pos116
#print axioms PaperB.Overlap107.both_symm116
#print axioms PaperB.Overlap107.both_sum116
