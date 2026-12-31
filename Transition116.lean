module
public import RootBound116

@[expose] public section

/-! Real transition matrix on ordered distinct pairs. The unused
diagonal states have zero rows and columns to simplify indexing. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1600000
variable {d q : ℕ} {θ ℓ r : ℝ} {i j k l : Fin q}

def base116 (q : ℕ) (θ : ℝ) := (1-θ)/((q:ℝ)-1)

def jump116 (θ : ℝ) (i k : Fin q) :=
  base116 q θ + if k=i then θ else 0

def trans116 (q : ℕ) (θ : ℝ) : Matrix (Cell q) (Cell q) ℝ :=
  Matrix.of fun a b =>
    if a.1 ≠ a.2 ∧ b.1 = a.2 ∧ b.2 ≠ a.2 then jump116 θ a.1 b.2 else 0

theorem edge116 (θ : ℝ) (h : i ≠ j) (h' : k ≠ j) :
    trans116 q θ (i,j) (j,k) = jump116 θ i k := ite_eq_left ⟨h,rfl,h'⟩

theorem broken116 (θ : ℝ) (i l : Fin q) (h : k ≠ j) :
    trans116 q θ (i,j) (k,l) = 0 := ite_eq_right (fun hh => h hh.2.1)

theorem diagonal116 (θ : ℝ) (i : Fin q) (b : Cell q) :
    trans116 q θ (i,i) b = 0 := ite_eq_right (fun hh => hh.1 rfl)

theorem reverse116 (θ : ℝ) (a b : Cell q) :
    trans116 q θ a b = trans116 q θ b.swap a.swap := by
  obtain ⟨i,j⟩ := a
  obtain ⟨k,l⟩ := b
  by_cases h : k = j
  · subst k
    simp only [trans116,Matrix.of_apply,Prod.swap,jump116]
    by_cases he : l = i
    · subst l; rfl
    simp [he,Ne.symm he,and_comm]
  rw [broken116 _ _ _ h]
  exact (broken116 θ l i (Ne.symm h)).symm

theorem left116 (θ : ℝ) (h : i ≠ j) (g : Cell q → ℝ) :
    ∑ b, trans116 q θ (i,j) b * g b =
      base116 q θ * ∑ k ∈ univ.erase j, g (j,k) + θ * g (j,i) := by
  rw [Fintype.sum_prod_type,sum_eq_single_of_mem j (mem_univ _)]
  · have he (k : Fin q) : trans116 q θ (i,j) (j,k) * g (j,k) =
        if k ≠ j then jump116 θ i k * g (j,k) else 0 := by
      by_cases hk : k = j
      · simp [hk,trans116]
      rw [ite_eq_left hk,edge116 _ h hk]
    simp_rw [he]
    rw [←sum_filter,show univ.filter (fun k => k ≠ j) = univ.erase j by ext; simp]
    simp only [jump116,add_mul,ite_mul,zero_mul,sum_add_distrib,←mul_sum]
    rw [sum_ite_eq',ite_eq_left (mem_erase.mpr ⟨h,mem_univ _⟩)]
  intro k _ hk
  exact sum_eq_zero fun l _ => by rw [broken116 _ _ _ hk,zero_mul]

theorem row_sum116 (θ : ℝ) (h : i ≠ j) :
    ∑ b, trans116 q θ (i,j) b = 1 := by
  have hq : 2 ≤ q := by omega
  have hu : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hpos : 0 < (q:ℝ)-1 := by linarith
  have he := left116 θ h (fun _ => 1)
  simp only [mul_one,sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one] at he
  rw [he,base116,div_mul_cancel₀ _ hpos.ne']
  ring

theorem column_sum116 (θ : ℝ) (h : i ≠ j) :
    ∑ a, trans116 q θ a (i,j) = 1 := by
  refine Eq.trans ?_ (row_sum116 θ (Ne.symm h))
  exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun a => reverse116 θ a (i,j)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.reverse116
#print axioms PaperB.Overlap107.left116
#print axioms PaperB.Overlap107.row_sum116
#print axioms PaperB.Overlap107.column_sum116
