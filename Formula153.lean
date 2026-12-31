module
public import Main152
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-! The alternating formula for the probability of seeing all other colours. This is an exact identity over ℝ, independent of any numerical precision used to evaluate it. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter Results110 EnsembleY50
variable {d q m n a b : ℕ}

def missed153 (f : Fin d → Fin m) : Finset (Fin m) :=
  univ.filter fun i => ∀ v, f v ≠ i

theorem cover153 (f : Fin d → Fin m) :
    (if Function.Surjective f then (1:ℝ) else 0) =
    ∑ S : Finset (Fin m), if S ⊆ missed153 f then (-1:ℝ)^S.card else 0 := by
  have hi : (missed153 f).powerset =
      univ.filter (fun S : Finset (Fin m) => S ⊆ missed153 f) := by
    ext
    simp
  have hh : missed153 f = ∅ ↔ Function.Surjective f := by
    simp [missed153,eq_empty_iff_forall_notMem,Function.Surjective]
  rw [←sum_filter,←hi]
  have h := congrArg (fun z : ℤ => (z:ℝ))
    (sum_powerset_neg_one_pow_card (x:=missed153 f))
  simpa only [Int.cast_sum,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_ite,
    Int.cast_zero,hh] using h.symm

theorem avoids153 (S : Finset (Fin m)) :
    ((univ.filter fun f : Fin d → Fin m => S ⊆ missed153 f).card:ℝ) =
      ((m:ℝ)-S.card)^d := by
  let e : {f : Fin d → Fin m // S ⊆ missed153 f} ≃ (Fin d → {i // i ∉ S}) :=
    { toFun := fun f v => ⟨f.val v,fun h => (mem_filter.mp (f.property h)).2 v rfl⟩
      invFun := fun g => ⟨fun v => (g v).val,fun i hi =>
        mem_filter.mpr ⟨mem_univ _,fun v hv => (g v).property ((congrArg (fun j => j ∈ S) hv).mpr hi)⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := Fintype.card_congr e
  have hm : S.card ≤ m := by simpa using card_le_univ S
  rw [Fintype.card_subtype,Fintype.card_fun,Fintype.card_subtype_compl,
    Fintype.card_fin,Fintype.card_fin,Fintype.card_coe] at h
  rw [h,Nat.cast_pow,Nat.cast_sub hm]

theorem formula_sum153 (d m : ℕ) :
    (Fintype.card {f : Fin d → Fin m // Function.Surjective f}:ℝ) =
      ∑ j ∈ range (m+1), (m.choose j:ℝ) * ((-1:ℝ)^j * ((m:ℝ)-j)^d) := by
  rw [Fintype.card_subtype,←sum_boole]
  simp_rw [cover153]
  rw [sum_comm]
  have h := sum_powerset_apply_card (x:= (univ : Finset (Fin m)))
    (fun j => (-1:ℝ)^j * ((m:ℝ)-j)^d)
  simp only [powerset_univ,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  rw [←h]
  refine sum_congr rfl fun S _ => ?_
  rw [←sum_filter,sum_const,nsmul_eq_mul,avoids153,mul_comm]

theorem formula153 (d : ℕ) (hq : 2 ≤ q) :
    coverFraction d q =
      let Q := q-1
      ∑ j ∈ range (Q+1), (-1:ℝ)^j * (Q.choose j:ℝ) * (1-(j:ℝ)/Q)^d := by
  let Q := q-1
  have hp : 0 < (Q:ℝ) := Nat.cast_pos.mpr (by unfold Q; omega)
  unfold coverFraction
  rw [formula_sum153,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow,
    sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [show (1:ℝ)-j/(Q:ℝ) = (Q-j)/(Q:ℝ) by field_simp,div_pow]
  unfold Q
  ring

end PaperB.Overlap107
#print axioms PaperB.Overlap107.cover153
#print axioms PaperB.Overlap107.avoids153
#print axioms PaperB.Overlap107.formula_sum153
#print axioms PaperB.Overlap107.formula153
