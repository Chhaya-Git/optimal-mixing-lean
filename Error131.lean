module
public import Loss131

@[expose] public section

/-! A uniform comparison with the empirical polynomial after division by the size of the assignment space. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {K V : Type} [Fintype K] [Fintype V] {q d n : ℕ}

def error131 (d k n : ℕ) : ℝ :=
  (1 - (n.descFactorial k : ℝ)/(n:ℝ)^k) * ((d:ℝ)*(d-1))^k

theorem error_limit131 (d k : ℕ) : Filter.Tendsto (error131 d k) Filter.atTop (nhds 0) := by
  have h := ((falling128 k).const_sub 1).mul_const (((d:ℝ)*(d-1))^k)
  rw [sub_self,zero_mul] at h
  exact h

theorem error_bound131 (hn : 0 < n) (ρ : Equiv.Perm K)
    (f : Fin n → marked118 (Fin q) d) :
    |(compatible130 ρ f : ℝ)/(n:ℝ)^(Fintype.card K) - polynomial131 ρ (singleData115 f)| ≤
      error131 d (Fintype.card K) n := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have he := relax131 ρ f
  rw [Fintype.card_fin] at he
  have hc := loss131 ρ f
  simp only [Fintype.card_fin] at hc
  have hd : ((d*(d-1):ℕ):ℝ) = (d:ℝ)*(d-1) := by cases d <;> simp
  have hb := (Nat.cast_le (α := ℝ)).mpr hc.2
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (Nat.descFactorial_le_pow _ _),
    Nat.cast_pow,Nat.cast_pow,hd] at hb
  have he' : polynomial131 ρ (singleData115 f) = (relaxed131 ρ f : ℝ)/(n:ℝ)^(Fintype.card K) := by
    rw [he,mul_comm,mul_div_cancel_right₀ _ (by positivity)]
  rw [he',
    ←sub_div,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)^(Fintype.card K)),
    abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hc.1)),neg_sub,
    div_le_iff₀ (by positivity)]
  rw [error131,mul_right_comm,sub_mul,one_mul,div_mul_cancel₀ _ (by positivity)]
  linarith

end PaperB.Overlap107
#print axioms PaperB.Overlap107.error_limit131
#print axioms PaperB.Overlap107.error_bound131
