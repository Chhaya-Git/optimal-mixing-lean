module
public import Combined99
public import Lift99
public import Can99

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Clear97
open Finset Redraw93 Real Penalty87 Flags.Secant.Adaptive Relation
set_option maxHeartbeats 1500000
variable {V C : Type*} {G : Network V} {B : Finset C} {S U : Finset V}
    {d q j p h : ℕ} {ℓ C₀ : ℝ}

variable [Fintype V]

theorem active_size99 {z : V → Option (Fin p)}
    (he : active z none \ Uᶜ = S) :
    (active z none).card ≤ S.card + (Fintype.card V-U.card) := by
  have hsub : active z none ⊆ S ∪ Uᶜ := by
    intro x hx
    by_cases h : x ∈ Uᶜ
    · exact mem_union.mpr (Or.inr h)
    exact mem_union.mpr (Or.inl (he ▸ mem_sdiff.mpr ⟨hx,h⟩))
  rw [← card_compl]
  exact (card_le_card hsub).trans (card_union_le _ _)

variable [Fintype C]

/-- At a given stage, the active sites after recoding are the free
sites still to be settled and the pinned sites with surviving names. -/
theorem canClear99 [Nonempty V] (hg : ready99 d G)
    (hq : eligible d (log d) (Fintype.card C))
    (hc : sparseClosed G.nb h Uᶜ) (hk : h+4 ≤ RangeF50.threshold (log d))
    (hw : (Uᶜ.card:ℝ) ≤ Fintype.card V/(2*(d:ℝ)*(log d)^10)) :
    CanClear99 G U C (74*Fintype.card C/100) := by
  intro S B j s hSU hj hB hsize hcurrent hsettled i hi
  have H := hg.2.2.2.2.1
  have hd : 1 ≤ (d:ℝ) := by linarith only [H.high,H.hl]
  have hql := (compare99 H hq).1
  let E := codec99 B (show B.card = Fintype.card C-j by omega)
  let z := E.encode ∘ s.val
  let A := Codec99.mask U z
  have he : active z none \ Uᶜ = S := by
    ext x
    rw [mem_sdiff,mem_active,notMem_compl]
    constructor
    · rintro ⟨hx,hu⟩
      by_contra hn
      exact (hsettled x hu hn) ((E.live _).mp hx)
    · exact fun hx => ⟨(E.live _).mpr (hcurrent x hx),hSU hx⟩
  have hw' := hw
  rw [card_compl] at hw'
  obtain ⟨hj',hactive⟩ := area99 H.hn hd H.min hql hj hsize
    (card_le_univ U) hw' (active_size99 he)
  obtain ⟨b,hb⟩ : ∃ b, E.encode i = some b := Option.ne_none_iff_exists'.mp ((E.live _).mpr hi)
  have ha : ∀ x ∉ Uᶜ, A x = univ :=
    fun _ hx => ite_eq_left (notMem_compl.mp hx)
  have hf : ∀ x ∈ Uᶜ, A x = {z x} := fun _ hx => ite_eq_right (mem_compl.mp hx)
  obtain ⟨v,hreach,hclear,hoff⟩ := combined99 hg hq hj' z A b (E.start s U) he ha hf hw hk
    (fun x hx => (hc x (notMem_compl.mpr (hSU hx))).le) hactive
  obtain ⟨a,hpath,hlift⟩ := E.lift99 hreach
  refine ⟨a,hpath,?_,?_⟩
  · intro x hx
    rw [hlift]
    exact E.same _ _ (hoff x hx)
  intro x hx
  have hxv : E.encode (a.val x) = v x := by
    rw [hlift]
    exact E.read _ _ x (hreach.blank_eq x)
  refine mem_erase.mpr ⟨fun h => hclear x hx (hxv.symm.trans
    ((congrArg E.encode h).trans hb)),(E.live _).mp ?_⟩
  rw [hxv]
  exact mt (hreach.blank_eq x).mp ((E.live _).mpr (hcurrent x hx))

end PaperB.Clear97
#print axioms PaperB.Clear97.active_size99
#print axioms PaperB.Clear97.canClear99
