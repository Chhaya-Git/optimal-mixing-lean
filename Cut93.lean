module
public import UpperX50

@[expose] public section

namespace PaperB.Redraw93
open Finset Real CutsC50

/-- Upper cut estimate normalised as a sum of neighbour counts. -/
theorem cut93 {V : Type*} [Fintype V] [Nonempty V] {G : Network V} {ℓ : ℝ}
    (h : UpperX50.Upper G ℓ 1024) (S T : Finset V) :
    (∑ y ∈ T, count G S y) ≤ (5/4*exp ℓ*S.card/Fintype.card V+1024*ℓ)*T.card +
      1024*ℓ*S.card := by
  have hn : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [← edges]
  field_simp
  linarith only [h S T]

/-- The upper cut bound forces the exceptional row set to be at most
as large as the sparse column set. -/
theorem sparse93 {n s ℓ m : ℝ} (hn : 0 < n) (hs : 0 < s) (hl : 0 < ℓ)
    (hm : m ≤ 5*n*ℓ/exp ℓ)
    (ha : 2055*ℓ*s < (5/4*exp ℓ*s/n+1024*ℓ)*m + 1024*ℓ*s) :
    s ≤ m := by
  have hb : 5/4*exp ℓ*s/n*m ≤ 25/4*ℓ*s := by
    apply (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 5/4*exp ℓ*s/n)).trans_eq
    field_simp
    norm_num
  apply le_of_mul_le_mul_left _ hl
  linarith only [ha,hb,mul_pos hl hs]

end PaperB.Redraw93

#print axioms PaperB.Redraw93.cut93
#print axioms PaperB.Redraw93.sparse93
