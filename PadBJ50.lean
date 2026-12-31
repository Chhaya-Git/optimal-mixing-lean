module
public import DefectBJ50

@[expose] public section

/-! Pad a colourable pairing by placing arbitrary pairs entirely inside a reserved block. -/
noncomputable section
open scoped Classical
open Finset Real SlotsBF50 CellBI50
namespace PadBJ50
set_option maxHeartbeats 1900000
variable {V X Y I J : Type*} [Fintype V] [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {g : V → I} {f : I → ℕ} {n d m s t k : ℕ} {ℓ z a b c : ℝ}

open DefectBJ50
variable {m₀ m₁ r : ℕ}
variable (W : Fin n ⊕ Fin r ≃ V) (M : Fin m₀ ⊕ Fin m₁ ≃ Fin m)

def pad (e : Deals (Fin n) d m₀) (u : Deals (Fin r) d m₁) : Deals V d m :=
  (Equiv.prodCongr M.symm (Equiv.refl Bool)).trans
    ((Equiv.sumProdDistrib _ _ _).trans ((Equiv.sumCongr e u).trans
      ((Equiv.sumProdDistrib _ _ _).symm.trans (Equiv.prodCongr W (Equiv.refl _)))))

omit [Fintype V] in
lemma eval (e : Deals (Fin n) d m₀) (u : Deals (Fin r) d m₁) (j : Fin m₀) (b : Bool) :
    pad W M e u (M (.inl j),b) = (W (.inl (e (j,b)).1),(e (j,b)).2) := by
  simp [pad]

omit [Fintype V] in
lemma injective (u : Deals (Fin r) d m₁) : Function.Injective (fun e => pad W M e u) := by
  intro e f h
  refine Equiv.ext ?_
  rintro ⟨j,b⟩
  have ht := DFunLike.congr_fun h (M (.inl j),b)
  rw [eval,eval] at ht
  have hs := congrArg Prod.snd ht
  exact Prod.ext (Sum.inl.inj (W.injective (congrArg Prod.fst ht))) hs

lemma weak [Nonempty I] (e : Deals (Fin n) d m₀) (u : Deals (Fin r) d m₁)
    (h : MomentsBH50.works I e) : defects I (pad W M e u) ≤ m₁ := by
  obtain ⟨g,hg⟩ := h
  let f := fun v : V => Sum.elim g (fun _ => Classical.arbitrary I) (W.symm v)
  have ht : bad (pad W M e u) f ⊆ univ.image (fun j : Fin m₁ => M (.inr j)) := by
    intro j hj
    obtain ⟨i,rfl⟩ := M.surjective j
    cases i with
    | inr i => exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
    | inl i =>
      exfalso
      apply hg i
      have he := (mem_filter.mp hj).2
      simp only [f,source,eval,Equiv.symm_apply_apply,Sum.elim_inl] at he
      exact he
  exact (DefectBJ50.le _ f).trans ((card_le_card ht).trans
    (card_image_le.trans_eq (by rw [card_univ,Fintype.card_fin])))

include W M in
theorem enlarge (I : Type*) [Fintype I] [Nonempty I] (u : Deals (Fin r) d m₁) :
    (univ.filter (MomentsBH50.works I (V:=Fin n) (d:=d) (m:=m₀))).card ≤
      (univ.filter (fun e : Deals V d m => (defects I e:ℝ) ≤ m₁)).card := by
  refine card_le_card_of_injOn _ ?_ (injective W M u).injOn
  intro e he
  exact mem_filter.mpr ⟨mem_univ _,Nat.cast_le.mpr (weak W M e u (mem_filter.mp he).2)⟩

end PadBJ50
#print axioms PadBJ50.enlarge
