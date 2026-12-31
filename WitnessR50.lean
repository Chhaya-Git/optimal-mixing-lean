module
public import ProposalR50

@[expose] public section

/-! A spectral graph with too many low scores has a large
set of failing centres passing the exterior degree test. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 PlanE50
open EdgesT50 ExposeT50 MissT50 HolesT50
namespace WitnessR50
set_option maxHeartbeats 1500000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
  {T W : Finset V} {m M q : ℕ} {u p r z d H A R : ℝ} {v y : V} {s t : Sample V}

open OuterR50 DegreeR50 ProposalR50 ScaleR50

def low (P : Plan G C) (m : ℕ) (z : ℝ) (v : V) :=
  v ∈ frozen P m ∧ P.score m v < z

def Bad (G : Network V) (C : Type*) [Fintype C] (m : ℕ) (d r H z : ℝ) :=
  Centred45.residual G d ∧ ∃ P : Plan G C,
    ((frozen P m).card:ℝ) ≤ r ∧ H*Fintype.card V < mass (low P m z)

abbrev Index (V C : Type*) := (V → C) × Finset V × C × Finset V × Finset V

def witness (m : ℕ) (d r H z : ℝ) (x : Index V C) (s : Sample V) :=
  event m d r H z x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 s

lemma split (A B : V → Prop) : mass A ≤ mass (fun v => A v ∧ B v) + mass (fun v => ¬ B v) := by
  unfold mass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro v _
  by_cases ha : A v <;> by_cases hb : B v <;> simp [ind,ha,hb]

variable [Nonempty V]

theorem find (L : Scale (Fintype.card V) (Fintype.card C) m d r H z A R)
    (hs : Bad (graph s) C m d r H z) :
    ∃ x ∈ (univ : Finset (Index V C)), witness m d r H z x s := by
  obtain ⟨hs,P,hr,hp⟩ := hs
  let T := frozen P m
  let f := gate (graph s) T (Fintype.card C) d
  let W := univ.filter fun v => low P m z v ∧ f v
  have hw : H*Fintype.card V/2 ≤ W.card := by
    have ht := split (low P m z) f
    have hb : mass (fun v => ¬ f v) ≤ H*Fintype.card V/2 :=
      DegreeR50.few L.degree L.colors hs L.spectral T
    have he : mass (fun v => low P m z v ∧ f v) = (W.card:ℝ) := by
      rw [mass_eq_card]
      exact_mod_cast congrArg card (show _ = W by
        ext v
        simp [W])
    rw [he] at ht
    linarith only [ht,hb,hp]
  refine ⟨(P.state.val,P.extra,P.ban,T,W),mem_univ _,?_,hr,hw,P,rfl,rfl,rfl,rfl,?_⟩
  · exact fun _ hv => (mem_filter.mp hv).2.1.1
  intro v hv
  exact ⟨(mem_filter.mp hv).2.2,(mem_filter.mp hv).2.1.2⟩

end WitnessR50
#print axioms WitnessR50.find
