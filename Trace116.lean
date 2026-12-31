module
public import Cube116

@[expose] public section

/-! Exact trace identities for loops, double edges and triangles. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1600000
variable {d q : ℕ} {θ ℓ r : ℝ} {i j k l : Fin q}

def delta116 (q : ℕ) (θ : ℝ) (n : ℕ) := (trans116 q θ ^ n).trace - 1

theorem diag_pow116 (θ : ℝ) {n : ℕ} (hn : 0 < n) (i : Fin q) (b : Cell q) :
    (trans116 q θ ^ n) (i,i) b = 0 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pow_succ',Matrix.mul_apply]
  exact sum_eq_zero fun c _ => by rw [diagonal116,zero_mul]

theorem trace_constant116 {n : ℕ} (hn : 0 < n) (hq : 1 ≤ q) {a : ℝ}
    (h : ∀ i j : Fin q, i ≠ j → (trans116 q θ ^ n) (i,j) (i,j) = a) :
    (trans116 q θ ^ n).trace = (q:ℝ)*(q-1:ℝ)*a := by
  change (∑ p : Cell q, (trans116 q θ ^ n) p p) = _
  rw [Fintype.sum_prod_type]
  have he (i : Fin q) : (∑ j, (trans116 q θ ^ n) (i,j) (i,j)) = ((q:ℝ)-1)*a := by
    rw [←add_sum_erase _ _ (mem_univ i),diag_pow116 θ hn,zero_add]
    rw [sum_congr rfl (fun j hj => h i j (Ne.symm (mem_erase.mp hj).1)),sum_const,nsmul_eq_mul,
      card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,Nat.cast_sub hq,Nat.cast_one]
  simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc]

theorem trace_loop116 (hq : 1 ≤ q) (θ : ℝ) : delta116 q θ 1 = -1 := by
  rw [delta116,trace_constant116 (a:=0) one_pos hq
    (fun i j h => by rw [pow_one,broken116 θ i j h]),mul_zero,zero_sub]

theorem trace_double116 (hq : 1 ≤ q) (θ : ℝ) :
    1+delta116 q θ 2 = (q:ℝ)*(q-1:ℝ)*(base116 q θ+θ)^2 := by
  rw [delta116,trace_constant116 (by decide : 0 < 2) hq (fun _ _ => return116 θ)]
  ring

theorem trace_triangle116 (hq : 2 ≤ q) (θ : ℝ) :
    1+delta116 q θ 3 = (1-1/((q:ℝ)-1)^2)*(1-θ)^3 := by
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hp : 0 < (q:ℝ)-1 := by linarith
  rw [delta116,trace_constant116 (by decide : 0 < 3) (by omega) (fun _ _ => three116 θ),
    base116]
  field_simp
  ring

end PaperB.Overlap107
#print axioms PaperB.Overlap107.diag_pow116
#print axioms PaperB.Overlap107.trace_constant116
#print axioms PaperB.Overlap107.trace_loop116
#print axioms PaperB.Overlap107.trace_double116
#print axioms PaperB.Overlap107.trace_triangle116
