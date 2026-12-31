module
public import Late98
public import ProbabilityZ50

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Clear97
open Finset
set_option maxHeartbeats 1000000

/-- Only the colours used on W must be in P. A map can identify colours
outside P, in particular sending a blank to any default name. -/
theorem legal_image99 {V C D : Type*} [DecidableEq D] {G : Network V}
    {W : Finset V} {t : V → C} {P : Finset C} {e : C → D}
    (hinj : Set.InjOn e (P : Set C)) (hW : ∀ y ∈ W, t y ∈ P) (x : V) :
    PartialZ50.legal G W (e ∘ t) (P.image e) x =
    (PartialZ50.legal G W t P x).image e := by
  ext j
  rw [PartialZ50.mem]
  constructor
  · rintro ⟨hj,hn⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_image.mpr ⟨i,PartialZ50.mem.mpr ⟨hi,fun y hy hw he =>
      hn y hy hw (congrArg e he)⟩,rfl⟩
  intro hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  obtain ⟨hip,hn⟩ := PartialZ50.mem.mp hi
  exact ⟨mem_image_of_mem e hip,fun y hy hw he =>
    hn y hy hw (hinj (hW y hw) hip he)⟩

theorem legal_card99 {V C D : Type*} [DecidableEq D] {G : Network V}
    {W : Finset V} {t : V → C} {P : Finset C} {e : C → D}
    (hinj : Set.InjOn e (P : Set C)) (hW : ∀ y ∈ W, t y ∈ P) (x : V) :
    (PartialZ50.legal G W (e ∘ t) (P.image e) x).card =
    (PartialZ50.legal G W t P x).card := by
  rw [legal_image99 hinj hW x]
  exact card_image_iff.mpr (fun _ hi _ hj =>
    hinj (PartialZ50.mem.mp hi).1 (PartialZ50.mem.mp hj).1)

theorem transport99 {V : Type*} [Fintype V] {G : Network V} {S : Finset V}
    {p Q h : ℕ} {ℓ : ℝ} (hg : ActiveZ50.Active G (Fin Q) ℓ) (hQ : 0 < Q)
    (hp : p ≤ Q) (hk : h+4 ≤ RangeF50.threshold ℓ) (hl : 10^36 ≤ ℓ)
    (hsh : WindowZ50.shrink (Fintype.card V) Q S.card p)
    (t : V → Option (Fin p)) (ht : PartialZ50.proper G S t)
    (hv : ∀ x ∈ S, t x ≠ none) :
    few98 G t (Finset.univ.erase none) h S (99/100) ℓ := by
  let P : Finset (Option (Fin p)) := univ.erase none
  let e : Option (Fin p) → Fin Q
    | none => ⟨0,hQ⟩
    | some i => Fin.castLE hp i
  have hinj : Set.InjOn e (P : Set (Option (Fin p))) := by
    intro i hi j hj hij
    have hi' : i ≠ none := (mem_erase.mp hi).1
    have hj' : j ≠ none := (mem_erase.mp hj).1
    cases i with
    | none => exact (hi' rfl).elim
    | some i =>
      cases j with
      | none => exact (hj' rfl).elim
      | some j => exact congrArg some (Fin.ext (congrArg (fun a : Fin Q => a.val) hij))
  have live (x : V) (hx : x ∈ S) : t x ∈ P :=
    mem_erase.mpr ⟨hv x hx,mem_univ _⟩
  have hP : (P.image e).card = p := by
    rw [card_image_iff.mpr hinj]
    unfold P
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_option,Fintype.card_fin]
    omega
  have bound (W : Finset V) (hW : W ⊆ S) :
      ((poor98 G t P h W).card : ℝ) ≤
        ActiveZ50.maxPoor (Fintype.card V) W.card ℓ * Fintype.card V := by
    have hw (y : V) (hy : y ∈ W) : t y ∈ P := live y (hW hy)
    have prop : PartialZ50.proper G W (e ∘ t) := fun x hx y hy hw' he =>
      ht x (hW hx) y hy (hW hw') (hinj (hw x hx) (hw y hw') he)
    have shrink : WindowZ50.shrink (Fintype.card V) (Fintype.card (Fin Q))
        W.card (P.image e).card := by
      rw [Fintype.card_fin,hP]
      unfold WindowZ50.shrink at hsh ⊢
      refine le_trans ?_ hsh
      gcongr
    refine le_trans ?_ (hg W (e ∘ t) (P.image e) prop
      (fun x hx => mem_image_of_mem e (hw x hx)) shrink)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [legal_card99 hinj hw x]
    exact (mem_filter.mp hx).2.trans hk
  constructor
  · refine (bound S (Subset.refl _)).trans (mul_le_mul_of_nonneg_right ?_
      (Nat.cast_nonneg _))
    unfold ActiveZ50.maxPoor
    split
    · unfold WindowZ50.tiny
      have h2 : 2 ≤ ℓ := by linarith only [hl]
      have hpow := le_self_pow₀ (show 1 ≤ ℓ by linarith only [h2]) (by decide : 10 ≠ 0)
      rw [div_le_iff₀ (by linarith only [h2,hpow] : 0 < ℓ^10)]
      linarith only [h2,hpow]
    exact le_rfl
  intro W hW hc
  refine (bound W hW).trans ?_
  rw [ActiveZ50.maxPoor,ite_eq_left hc,WindowZ50.tiny,div_mul_eq_mul_div,one_mul]

end PaperB.Clear97
#print axioms PaperB.Clear97.legal_image99
#print axioms PaperB.Clear97.legal_card99
#print axioms PaperB.Clear97.transport99
