module
public import Types114

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
variable {q : ℕ}

private def rename114 (a : Fin q) : {j : Fin q // j ≠ a} ≃ Fin (q-1) :=
  Fintype.equivOfCardEq (by
    have he : univ.filter (fun j : Fin q => j ≠ a) = univ.erase a := by ext; simp
    rw [Fintype.card_subtype,he,card_erase_of_mem (mem_univ a),card_univ,
      Fintype.card_fin,Fintype.card_fin])

private def oneEquiv114 (a : Fin q) (d : ℕ) :
    {z : Fin d → Fin q // validOne114 a z} ≃
    {z : Fin d → Fin (q-1) // Function.Surjective z} where
  toFun z := ⟨fun k => rename114 a ⟨z.1 k,z.2.1 k⟩,by
    intro y
    obtain ⟨i,hi⟩ := z.2.2 _ ((rename114 a).symm y).2
    exact ⟨i,(rename114 a).eq_symm_apply.mp (Subtype.ext hi)⟩⟩
  invFun z := ⟨fun k => ((rename114 a).symm (z.1 k)).1,by
    refine ⟨fun k => ((rename114 a).symm (z.1 k)).2,?_⟩
    intro j hj
    obtain ⟨i,hi⟩ := z.2 (rename114 a ⟨j,hj⟩)
    exact ⟨i,by simp [hi]⟩⟩
  left_inv z := by
    apply Subtype.ext
    funext i
    simp
  right_inv z := by
    apply Subtype.ext
    funext i
    simp

theorem card_one114 (hq : 3 ≤ q) (a : Fin q) (d : ℕ) :
    ((univ.filter (fun z : Fin d → Fin q => validOne114 a z)).card : ℝ) =
      ((q:ℝ)-1)^d * Draw84.p d (q-1) := by
  have hs : 0 < ((q-1:ℕ):ℝ) := by exact_mod_cast (show 0 < q-1 by omega)
  rw [←Fintype.card_subtype, Fintype.card_congr (oneEquiv114 a d),
    Draw84.p_eq_surjective_fraction d (q-1) (by omega), Fintype.card_fun,
    Fintype.card_fin,Fintype.card_fin,Nat.cast_pow,
    ←show ((q-1:ℕ):ℝ) = (q:ℝ)-1 by rw [Nat.cast_sub (by omega),Nat.cast_one]]
  field_simp

end PaperB.Overlap107
#print axioms PaperB.Overlap107.card_one114
