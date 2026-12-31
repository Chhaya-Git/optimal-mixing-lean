module
public import RepairBN50

@[expose] public section

/-! The small-palette target exists on the spectral event up to an explicit exceptional probability. -/
noncomputable section
open scoped Classical
open Finset Real SlotsBF50 RangeF50 PaperB TargetBB50
namespace TargetBN50
set_option maxHeartbeats 1900000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I] {G : Network V}
    {S T : Finset V} {n d m k q : ℕ} {ℓ : ℝ}

open DefectBJ50 GraphBM50 EdgeBL50

def error (n d : ℕ) (ℓ : ℝ) :=
  exp (-(4*(d:ℝ)^2)-BudgetBK50.rate n d ℓ/100)

lemma mono {A B : Deals V d m → Prop} (h : ∀ e, A e → B e) : prob A ≤ prob B := by
  unfold prob
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  exact card_le_card (fun e he => mem_filter.mpr ⟨mem_univ _,h e (mem_filter.mp he).2⟩)

theorem probability (H : Range (Fintype.card V) d (Fintype.card C) ℓ)
    (hm : Even (Fintype.card V*d)) :
    EnsembleY50.uniform d (fun G : Network V => ¬(Centred45.residual G d → Small G C)) ≤
      error (Fintype.card V) d ℓ := by
  obtain ⟨m,hm⟩ := hm
  rw [← two_mul] at hm
  let I := Fin (PaletteBK50.count (Fintype.card C))
  have hk := (PaletteBK50.fit H).min
  let _ : Nonempty I := ⟨⟨0,by omega⟩⟩
  have hv := TinyM50.order H.data
  apply le_of_mul_le_mul_left _ (exp_pos (-4*(d:ℝ)^2))
  refine (SimpleBM50.conditioning (Nat.cast_pos.mp H.data.hd) hm (by omega) _).trans ?_
  have he : exp (-4*(d:ℝ)^2)*error (Fintype.card V) d ℓ =
      exp (-(8*(d:ℝ)^2)-BudgetBK50.rate (Fintype.card V) d ℓ/100) := by
    rw [error,← exp_add];congr 1;ring
  rw [he]
  refine (mono ?_).trans (ConcentrationBK50.probability H hm)
  rintro e ⟨hs,hf⟩
  by_contra! hz
  exact hf (fun spec => RepairBN50.repair (I:=I) H
    (by simp [I]) e hs spec hz)

end TargetBN50
#print axioms TargetBN50.probability
