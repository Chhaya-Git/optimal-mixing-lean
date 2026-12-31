module
public import JointPort115
public import Orbit115
public import Opposite115
public import RealiseCheck115

@[expose] public section

/-! For a fixed ordering the neighbour words are determined by the
source colours. Conversely, a collection of words is realised precisely
when the two labels of every pair of ports are reversals of one another.
Thus we may count colourings first or sum realisation probabilities first. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1500000

variable {I J V A : Type} {d : ℕ}

section Pairing
variable (e : J × Bool ≃ I) (σ : Equiv.Perm I)

/-- The mate of a port in the ordering obtained by applying σ to the
reference pairs indexed by J. -/
def mate115 (x : I) : I :=
  let k := e.symm (σ.symm x)
  σ (e (k.1,!k.2))

theorem mate_apply115 (j : J) (u : Bool) :
    mate115 e σ (σ (e (j,u))) = σ (e (j,!u)) := by
  simp [mate115]

theorem mate_involutive115 : Function.Involutive (mate115 e σ) := by
  intro x
  obtain ⟨⟨j,u⟩,rfl⟩ := (e.trans σ).surjective x
  change mate115 e σ (mate115 e σ (σ (e (j,u)))) = σ (e (j,u))
  rw [mate_apply115,mate_apply115,Bool.not_not]

theorem mate_ne115 (x : I) : mate115 e σ x ≠ x := by
  obtain ⟨⟨j,u⟩,rfl⟩ := (e.trans σ).surjective x
  change mate115 e σ (σ (e (j,u))) ≠ σ (e (j,u))
  rw [mate_apply115,σ.injective.ne_iff,e.injective.ne_iff]
  cases u <;> simp

theorem opp_mate115 {R : A → A} (hr : Function.Involutive R) (g : I → A) :
    opp115 e R (g ∘ σ) ↔ ∀ x, g (mate115 e σ x) = R (g x) := by
  constructor
  · intro h x
    obtain ⟨⟨j,u⟩,rfl⟩ := (e.trans σ).surjective x
    change g (mate115 e σ (σ (e (j,u)))) = R (g (σ (e (j,u))))
    rw [mate_apply115]
    cases u
    · exact h j
    · exact ((hr (g (σ (e (j,false))))).symm.trans (congrArg R (h j).symm))
  intro h j
  have hj := h (σ (e (j,false)))
  rw [mate_apply115] at hj
  exact hj

end Pairing

variable (e : J × Bool ≃ V × Fin d) (σ : Equiv.Perm (V × Fin d))

def decorate115 (c : V → A) (v : V) : A × (Fin d → A) :=
  (c v, fun i => c (mate115 e σ (v,i)).1)

theorem decorate_injective115 : Function.Injective (decorate115 (A:=A) e σ) :=
  fun _ _ he => funext fun v => congrArg Prod.fst (congrFun he v)

theorem decorate_opp115 (c : V → A) :
    opp115 e Prod.swap (ports115 (decorate115 e σ c) ∘ σ) := by
  apply (opp_mate115 e σ (R:=Prod.swap) (fun _ => rfl) _).mpr
  intro x
  change (c (mate115 e σ x).1,c (mate115 e σ (mate115 e σ x)).1) =
    (c (mate115 e σ x).1,c x.1)
  rw [mate_involutive115 e σ x]

theorem decorate_recover115 (f : V → A × (Fin d → A))
    (h : opp115 e Prod.swap (ports115 f ∘ σ)) :
    decorate115 e σ (fun v => (f v).1) = f := by
  have he := (opp_mate115 e σ (R:=Prod.swap) (fun _ => rfl) _).mp h
  funext v
  exact Prod.ext rfl (funext fun i => congrArg Prod.fst (he (v,i)))

variable [Fintype V] [Fintype A]

theorem realise_card115 (s : Finset (V → A × (Fin d → A))) :
    (univ.filter (fun c : V → A => decorate115 e σ c ∈ s)).card =
      (s.filter fun f => opp115 e Prod.swap (ports115 f ∘ σ)).card := by
  have he :
      (univ.filter (fun c : V → A => decorate115 e σ c ∈ s)).image (decorate115 e σ) =
      s.filter fun f => opp115 e Prod.swap (ports115 f ∘ σ) := by
    ext f
    constructor
    · intro h
      obtain ⟨c,hc,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨(mem_filter.mp hc).2,decorate_opp115 e σ c⟩
    intro h
    obtain ⟨hs,ho⟩ := mem_filter.mp h
    have hf := decorate_recover115 e σ f ho
    exact mem_image.mpr ⟨fun v => (f v).1,mem_filter.mpr ⟨mem_univ _,hf.symm ▸ hs⟩,hf⟩
  rw [←he,card_image_of_injective _ (decorate_injective115 e σ)]

theorem realise115 (s : Finset (V → A × (Fin d → A))) :
    (∑ τ : Equiv.Perm (V × Fin d),
      ((univ.filter fun c : V → A => decorate115 e τ c ∈ s).card:ℝ)) /
      Fintype.card (Equiv.Perm (V × Fin d)) =
    ∑ f ∈ s, shuffle115 (ports115 f) (opp115 e Prod.swap) := by
  simp_rw [realise_card115]
  exact shuffle_family115 s ports115 (opp115 e Prod.swap)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.mate_involutive115
#print axioms PaperB.Overlap107.mate_ne115
#print axioms PaperB.Overlap107.opp_mate115
#print axioms PaperB.Overlap107.decorate_opp115
#print axioms PaperB.Overlap107.decorate_recover115
#print axioms PaperB.Overlap107.realise_card115
#print axioms PaperB.Overlap107.realise115
