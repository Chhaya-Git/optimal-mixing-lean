module
public import Price93

@[expose] public section
noncomputable section
namespace PaperB.Tables92
open Real

/-- Minimum fraction used by both clauses of the counting lemma. -/
def fraction (B : ℝ) := 1/(20*(1+2*B))

/-- Extra margin in the heavy-colour test. -/
def margin (B : ℝ) := 1+10^8*(20*(1+2*B))

theorem parameters {ℓ B : ℝ} (hB : 1 < B) (hp : 0 < ℓ)
    (h : 10^10*(1+2*B) ≤ log ℓ) :
    0 < fraction B ∧ 2 ≤ margin B ∧ margin B ≤ ℓ ∧
    10^8 ≤ (margin B-1)*fraction B ∧
    128 ≤ ℓ*fraction B ∧ 120000*ℓ ≤ threshold (margin B) (fraction B) ℓ := by
  have hb : 0 < 20*(1+2*B) := by linarith
  have hf : 0 < fraction B := one_div_pos.mpr hb
  have hh := log_le_sub_one_of_pos hp
  have hk : margin B ≤ ℓ := by unfold margin; linarith
  have hk' : 2 ≤ margin B := by unfold margin; linarith
  refine ⟨hf,hk',hk,?_,?_,price93 hp hf ?_⟩
  · rw [margin,add_sub_cancel_left,fraction,mul_assoc,mul_one_div,div_self hb.ne',mul_one]
  · rw [fraction,mul_one_div,le_div_iff₀ hb]
    linarith
  · have ht := log_le_sub_one_of_pos (by positivity : 0 < 120000*128/fraction B)
    apply le_trans (add_le_add le_rfl ht)
    rw [fraction,div_div_eq_mul_div,div_one,margin]
    linarith

end PaperB.Tables92
#print axioms PaperB.Tables92.parameters
