module
public import Defs144

@[expose] public section

/-! Sampling distinct elements by a uniform permutation costs at most
a factor two relative to independent uniform draws in the stated range. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1500000

theorem descending145 {N d : ℕ} (hu : 2*d^2 ≤ N) (hd : 0 < d) :
    (N:ℝ)^d ≤ 2*(N.descFactorial d:ℝ) := by
  have hn : d ≤ N := by nlinarith only [hu,hd]
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr (hd.trans_le hn)
  have hle : (d:ℝ) ≤ N := Nat.cast_le.mpr hn
  have hsmall : 2*(d:ℝ)^2 ≤ N := by exact_mod_cast hu
  have hr : (d:ℝ)/N ≤ 1 := (div_le_one hp).mpr hle
  have h₀ : 1/2 ≤ 1+(d:ℝ)*(-((d:ℝ)/N)) := by
    rw [mul_neg,←mul_div_assoc,←sq]
    linarith only [(div_le_iff₀ hp).mpr
      (show (d:ℝ)^2 ≤ 1/2*N by linarith only [hsmall])]
  have h₁ := h₀.trans (one_add_mul_le_pow
    (show (-2:ℝ) ≤ -((d:ℝ)/N) by linarith only [hr]) d)
  rw [←sub_eq_add_neg,show 1-(d:ℝ)/N = ((N:ℝ)-d)/N by field_simp,div_pow,
    le_div_iff₀ (by positivity)] at h₁
  have h₂ : (N-d)^d ≤ N.descFactorial d :=
    (Nat.pow_le_pow_left (Nat.sub_le_sub_right (Nat.le_succ N) d) d).trans
      (Nat.pow_sub_le_descFactorial N d)
  have h₃ := Nat.cast_le (α:=ℝ) |>.mpr h₂
  rw [Nat.cast_pow,Nat.cast_sub hn] at h₃
  linarith only [h₁,h₃]

theorem inject145 {U : Type} [Fintype U] {d : ℕ} (f : Fin d ↪ U)
    (P : (Fin d → U) → Prop) (hu : 2*d^2 ≤ Fintype.card U) (hd : 0 < d) :
    ((univ.filter fun σ : Equiv.Perm U => P (σ ∘ f)).card:ℝ) /
      Fintype.card (Equiv.Perm U) ≤ 2 * (((univ.filter P).card:ℝ) / Fintype.card (Fin d → U)) := by
  let E : (Fin d ↪ U) → Prop := fun i => P i
  have h : (univ.filter E).card ≤ (univ.filter P).card := by
    refine card_le_card_of_injOn (fun i : Fin d ↪ U => (i : Fin d → U)) ?_ ?_
    · exact fun _ hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
    · exact fun _ _ _ _ he => Function.Embedding.ext (congrFun he)
  refine (uniform128 f E).trans_le ?_
  let _ : Nonempty (Fin d ↪ U) := ⟨f⟩
  let _ : Nonempty (Fin d → U) := ⟨f⟩
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have hc : (Fintype.card (Fin d → U):ℝ) ≤ 2 * (Fintype.card (Fin d ↪ U):ℝ) := by
    rw [Fintype.card_fun,Fintype.card_embedding_eq,Fintype.card_fin,Nat.cast_pow]
    exact descending145 hu hd
  exact (mul_le_mul (Nat.cast_le.mpr h) hc (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans_eq
    (by ring)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.descending145
#print axioms PaperB.Overlap107.inject145
