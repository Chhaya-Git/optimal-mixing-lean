module
public import Main129

@[expose] public section

/-! Given a fixed collection of disjoint forced pairs, the mate of a
fresh port is uniform among the still unused ports with opposite label.
The equality is stated in counts, so it applies to empty events too. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1500000
variable {I J K A : Type} [Fintype I]

def conditioned130 (e : J × Bool ≃ I) (R : A → A) (g : I → A) (t : K × Bool ↪ I) :=
  univ.filter fun σ : Equiv.Perm I => opp115 e R (g ∘ σ) ∧
    ∀ i, mate115 e σ (t (i,true)) = t (i,false)

def available130 (g : I → A) (t : K × Bool ↪ I) (v : I) :=
  univ.filter fun z => g z = g v ∧ z ∉ Set.range t

omit [Fintype I] in
theorem mate_relabel130 (e : J × Bool ≃ I) (σ ρ : Equiv.Perm I) (x : I) :
    mate115 e (ρ*σ) (ρ x) = ρ (mate115 e σ x) := by
  obtain ⟨⟨j,b⟩,rfl⟩ := (e.trans σ).surjective x
  change mate115 e (ρ*σ) ((ρ*σ) (e (j,b))) = ρ (mate115 e σ (σ (e (j,b))))
  rw [mate_apply115,mate_apply115]
  rfl

theorem conditioned_relabel130 (e : J × Bool ≃ I) (R : A → A) (g : I → A)
    (t : K × Bool ↪ I) (σ ρ : Equiv.Perm I)
    (hg : ∀ x, g (ρ x) = g x) (ht : ∀ i, ρ (t i) = t i) :
    ρ*σ ∈ conditioned130 e R g t ↔ σ ∈ conditioned130 e R g t := by
  have he : (g ∘ ⇑(ρ*σ)) = g ∘ σ := funext fun x => hg (σ x)
  simp only [conditioned130,mem_filter,mem_univ,true_and,he]
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  have h := mate_relabel130 e σ ρ (t (i,true))
  rw [ht] at h
  rw [h,←ht (i,false),ρ.injective.eq_iff,ht]

theorem conditioned_fiber130 (e : J × Bool ≃ I) (R : A → A) (g : I → A)
    (t : K × Bool ↪ I) {u v z : I} (hne : g v ≠ g u) (hv : v ∉ Set.range t)
    (hz : z ∈ available130 g t v) :
    ((conditioned130 e R g t).filter fun σ => mate115 e σ u = z).card =
      ((conditioned130 e R g t).filter fun σ => mate115 e σ u = v).card := by
  obtain ⟨hgz,hz'⟩ := (mem_filter.mp hz).2
  let ρ := Equiv.swap z v
  have hg (x : I) : g (ρ x) = g x := by
    by_cases hx : x = z
    · rw [hx,show ρ z = v from Equiv.swap_apply_left _ _,hgz]
    by_cases hy : x = v
    · rw [hy,show ρ v = z from Equiv.swap_apply_right _ _,hgz]
    rw [show ρ x = x from Equiv.swap_apply_of_ne_of_ne hx hy]
  have ht (i : K × Bool) : ρ (t i) = t i :=
    Equiv.swap_apply_of_ne_of_ne (fun h => hz' ⟨i,h⟩) (fun h => hv ⟨i,h⟩)
  have hu : ρ u = u := Equiv.swap_apply_of_ne_of_ne
    (fun h => hne (hgz.symm.trans (congrArg g h.symm)))
    (fun h => hne (congrArg g h.symm))
  refine card_equiv (Equiv.mulLeft ρ) fun σ => ?_
  change σ ∈ _ ↔ ρ*σ ∈ _
  rw [mem_filter,mem_filter,conditioned_relabel130 e R g t σ ρ hg ht]
  have hm := mate_relabel130 e σ ρ u
  rw [hu] at hm
  rw [hm,←show ρ z = v from Equiv.swap_apply_left _ _,ρ.injective.eq_iff]

theorem condition130 (e : J × Bool ≃ I) {R : A → A} (hr : Function.Involutive R)
    (g : I → A) (t : K × Bool ↪ I) {u v : I} (hg : g v = R (g u)) (hne : g v ≠ g u)
    (hu : u ∉ Set.range t) (hv : v ∉ Set.range t) :
    (conditioned130 e R g t).card = (available130 g t v).card *
      ((conditioned130 e R g t).filter fun σ => mate115 e σ u = v).card := by
  have hm : Set.MapsTo (fun σ => mate115 e σ u)
      ↑(conditioned130 e R g t) ↑(available130 g t v) := by
    intro σ hσ
    obtain ⟨ho,hf⟩ := (mem_filter.mp hσ).2
    refine mem_filter.mpr ⟨mem_univ _,((opp_mate115 e σ hr g).mp ho u).trans hg.symm,?_⟩
    rintro ⟨⟨i,b⟩,he⟩
    apply hu
    cases b
    · exact ⟨(i,true),(mate_involutive115 e σ).injective ((hf i).trans he)⟩
    exact ⟨(i,false),(hf i).symm.trans
      ((congrArg (mate115 e σ) he).trans (mate_involutive115 e σ u))⟩
  rw [card_eq_sum_card_fiberwise hm,←smul_eq_mul,←sum_const]
  exact sum_congr rfl fun _ hz => conditioned_fiber130 e R g t hne hv hz

end PaperB.Overlap107
#print axioms PaperB.Overlap107.mate_relabel130
#print axioms PaperB.Overlap107.conditioned_relabel130
#print axioms PaperB.Overlap107.conditioned_fiber130
#print axioms PaperB.Overlap107.condition130
