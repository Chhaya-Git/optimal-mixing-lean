module
public import Word84

@[expose] public section

noncomputable section
namespace PaperB.Draw84
open scoped Classical

/-- If there is at least one position per name and the alphabet is nonempty,
the uniform word has positive probability of hitting every name. -/
theorem p_pos {d k : ℕ} (hk : 0 < k) (hkd : k ≤ d) : 0 < p d k := by
  let f : Fin d → Fin k := fun i => ⟨i.val % k, Nat.mod_lt _ hk⟩
  have hf : Function.Surjective f := by
    intro y
    exact ⟨⟨y.val, lt_of_lt_of_le y.isLt hkd⟩, Fin.ext (Nat.mod_eq_of_lt y.isLt)⟩
  rw [p_eq_surjective_fraction d k hk]
  apply div_pos
  · exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨f, hf⟩⟩)
  · exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨f⟩)

end PaperB.Draw84
