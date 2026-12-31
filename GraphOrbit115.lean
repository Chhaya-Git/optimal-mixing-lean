module
public import GraphValid115
public import GraphAverage115

@[expose] public section

/-! A frozen colouring sees every label already in any closed
neighbourhood. Its orbit under relabelling has size q!, and every
point of this orbit forms a singleton component for single-site moves. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1500000
variable {V : Type} {G : Network V} {q d : ℕ} {c : V → Fin q}

namespace frozen115
variable (h : frozen115 G c)
include h

theorem surjective [Nonempty V] : Function.Surjective c := by
  obtain ⟨v⟩ := ‹Nonempty V›
  intro a
  by_cases he : a = c v
  · exact ⟨v,he.symm⟩
  obtain ⟨w,_,hw⟩ := (h v).2 a he
  exact ⟨w,hw⟩

theorem degree (v : V) : q - 1 ≤ (G.nb v).card := by
  have hs : univ.erase (c v) ⊆ (G.nb v).image c := by
    intro a ha
    exact mem_image.mpr ((h v).2 a (mem_erase.mp ha).1)
  simpa only [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] using
    (card_le_card hs).trans card_image_le

theorem permute (σ : Equiv.Perm (Fin q)) : frozen115 G (σ ∘ c) := by
  intro v
  refine ⟨fun w hw => σ.injective.ne ((h v).1 w hw),?_⟩
  intro a ha
  obtain ⟨b,rfl⟩ := σ.surjective a
  obtain ⟨w,hw,he⟩ := (h v).2 b (fun hb => ha (congrArg σ hb))
  exact ⟨w,hw,congrArg σ he⟩

theorem faithful [Nonempty V] : Function.Injective (fun σ : Equiv.Perm (Fin q) => σ ∘ c) := by
  intro σ τ he
  ext i
  obtain ⟨v,rfl⟩ := h.surjective i
  exact congrArg Fin.val (congrFun he v)

theorem factorial [Nonempty V] [Fintype V] :
    q.factorial ≤ (univ.filter fun f : V → Fin q => frozen115 G f).card := by
  have hs : univ.image (fun σ : Equiv.Perm (Fin q) => σ ∘ c) ⊆
      univ.filter (fun f : V → Fin q => frozen115 G f) := by
    intro f hf
    obtain ⟨σ,_,rfl⟩ := mem_image.mp hf
    exact mem_filter.mpr ⟨mem_univ _,h.permute σ⟩
  simpa only [card_image_of_injective _ h.faithful,card_univ,Fintype.card_perm,
    Fintype.card_fin] using card_le_card hs

theorem components [Nonempty V] [Fintype V] :
    ∃ S : Finset (G.State (Fin q)), S.card = q.factorial ∧
      ∀ s ∈ S, frozen115 G s.val ∧
        ∀ t, Relation.ReflTransGen (G.move univ) s t → t = s := by
  let F : Equiv.Perm (Fin q) → G.State (Fin q) :=
    fun σ => ⟨σ ∘ c,(h.permute σ).proper⟩
  have hi : Function.Injective F :=
    fun _ _ he => h.faithful (congrArg Subtype.val he)
  refine ⟨univ.image F,?_,?_⟩
  · rw [card_image_of_injective _ hi,card_univ,Fintype.card_perm,Fintype.card_fin]
  intro s hs
  obtain ⟨σ,_,rfl⟩ := mem_image.mp hs
  exact ⟨h.permute σ,(frozen_reach115 G (F σ)).mp (h.permute σ)⟩

theorem disconnected [Nonempty V] [Fintype V] (hq : 2 ≤ q) :
    ¬ ∀ s t : G.State (Fin q), Relation.ReflTransGen (G.move univ) s t := by
  intro hc
  let a : Fin q := ⟨0,by omega⟩
  let b : Fin q := ⟨1,by omega⟩
  let σ := Equiv.swap a b
  let s : G.State (Fin q) := ⟨c,h.proper⟩
  let t : G.State (Fin q) := ⟨σ ∘ c,(h.permute σ).proper⟩
  have he := (frozen_reach115 G s).mp h t (hc s t)
  obtain ⟨v,hv⟩ := h.surjective a
  have h' : σ (c v) = c v := congrArg (fun z : G.State (Fin q) => z.val v) he
  rw [hv,show σ a = b from Equiv.swap_apply_left _ _] at h'
  exact (show (1:ℕ) ≠ 0 by decide) (congrArg Fin.val h')

end frozen115

theorem no_frozen115 [Nonempty V] (hd : d < q-1) (hg : ∀ v, (G.nb v).card = d) :
    ¬∃ c : V → Fin q, frozen115 G c := by
  rintro ⟨c,hc⟩
  obtain ⟨v⟩ := ‹Nonempty V›
  exact hd.not_ge ((hc.degree v).trans_eq (hg v))

theorem no_frozen_uniform115 (V : Type) [Nonempty V] [Fintype V] (hd : d < q-1) :
    EnsembleY50.uniform d (fun G : Network V => ∃ c : V → Fin q, frozen115 G c) = 0 := by
  rw [EnsembleY50.uniform,←sum_boole]
  apply div_eq_zero_iff.mpr
  left
  exact sum_eq_zero fun _ hg => ite_eq_right (no_frozen115 hd (EnsembleY50.mem.mp hg))

end PaperB.Overlap107
#print axioms PaperB.Overlap107.frozen115.surjective
#print axioms PaperB.Overlap107.frozen115.degree
#print axioms PaperB.Overlap107.frozen115.permute
#print axioms PaperB.Overlap107.frozen115.faithful
#print axioms PaperB.Overlap107.frozen115.factorial
#print axioms PaperB.Overlap107.frozen115.components
#print axioms PaperB.Overlap107.frozen115.disconnected
#print axioms PaperB.Overlap107.no_frozen115
#print axioms PaperB.Overlap107.no_frozen_uniform115
