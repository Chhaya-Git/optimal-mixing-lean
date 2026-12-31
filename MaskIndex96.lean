module
public import Holes96
public import SmallR50

@[expose] public section

/-! The graph is sampled on all vertices. For a proposed active set S,
only edges with both endpoints in S are retained in the plan.
The slot for a ban set in the existing witness index now records S. -/
noncomputable section
open scoped Classical
namespace PaperB.Masked96
open Finset Real Rare44 PlanE50 EdgesT50 ExposeT50 OuterR50 DegreeR50
open ScaleR50 ProposalR50
open WitnessR50 (low Index)

variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
    {m : ℕ} {d r H z A R : ℝ} {s : Sample V}

/-- A single bad event covers every active set and every choice of pins.
The spectral assumption is on the original graph only. -/
def Bad (G : Network V) (C : Type*) [Fintype C] (m : ℕ) (d r H z : ℝ) :=
  Centred45.residual G d ∧
    ∃ (S : Finset V) (P : Plan (Free45.cut G Sᶜ) C), P.extra = ∅ ∧
      ((frozen P m).card:ℝ) ≤ r ∧ H*Fintype.card V < mass (low P m z)

theorem bound (hs : Centred45.residual G d) (hb : ¬ Bad G C m d r H z)
    (S : Finset V) (P : Plan (Free45.cut G Sᶜ) C) (he : P.extra = ∅)
    (hr : ((frozen P m).card:ℝ) ≤ r) :
    mass (low P m z) ≤ H*Fintype.card V :=
  le_of_not_gt fun hf => hb ⟨hs,S,P,he,hr,hf⟩

def witness (m : ℕ) (d r H z : ℝ) (x : Index V C) (s : Sample V) :=
  event m d r H z x.1 ∅ x.2.2.1 x.2.2.2.1 x.2.2.2.2 (mask x.2.1 s)

variable [Nonempty V]

theorem find (L : Scale (Fintype.card V) (Fintype.card C) m d r H z A R)
    (hs : Bad (graph s) C m d r H z) :
    ∃ x ∈ (univ : Finset (Index V C)), witness m d r H z x s := by
  obtain ⟨hs,S,h⟩ := hs
  rw [← mask_graph S s] at h
  obtain ⟨P,hE,hr,hp⟩ := h
  let T := frozen P m
  let f := gate (graph s) T (Fintype.card C) d
  let W := univ.filter fun v => low P m z v ∧ f v
  have hw : H*Fintype.card V/2 ≤ W.card := by
    have ht := WitnessR50.split (low P m z) f
    have hb : mass (fun v => ¬ f v) ≤ H*Fintype.card V/2 :=
      DegreeR50.few L.degree L.colors hs L.spectral T
    have he : mass (fun v => low P m z v ∧ f v) = (W.card:ℝ) := by
      rw [mass_eq_card]
      exact_mod_cast congrArg card (show _ = W by ext v; simp [W])
    rw [he] at ht
    linarith only [ht,hb,hp]
  refine ⟨(P.state.val,S,P.ban,T,W),mem_univ _,?_,hr,hw,P,rfl,hE,rfl,rfl,?_⟩
  · exact fun _ hv => (mem_filter.mp hv).2.1.1
  intro v hv
  exact ⟨gate_mask S (mem_filter.mp hv).2.2,(mem_filter.mp hv).2.1.2⟩

theorem independent (L : Scale (Fintype.card V) (Fintype.card C) m d r H z A R) :
    prob (d/Fintype.card V) (fun s : Sample V => Bad (graph s) C m d r H z) ≤
      UniformR50.error (Fintype.card V) (Fintype.card C) H z A := by
  have hp := div_nonneg L.degree (Nat.cast_nonneg (Fintype.card V))
  refine (TrialsT50.union hp L.density.le (univ : Finset (Index V C))
    (f:=witness m d r H z) (fun _ hs => find L hs)).trans ?_
  refine (sum_le_sum (g:=fun _ => penalty (Fintype.card V) H z A)
    fun x _ => single L x.2.1 x.1 ∅ x.2.2.1 x.2.2.2.1 x.2.2.2.2).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ,UniformR50.count]
  simp [UniformR50.error]

theorem rare (L : Scale (Fintype.card V) (Fintype.card C) m d r H z A R)
    (hd : 8 ≤ d) (hq : (Fintype.card C:ℝ) ≤ d) (he : 32*log d ≤ exp A*H*z) :
    prob (d/Fintype.card V) (fun s : Sample V => Bad (graph s) C m d r H z) ≤
      SmallR50.margin (Fintype.card V) d :=
  (independent L).trans (SmallR50.error_le Fintype.card_pos hd hq he)

end PaperB.Masked96
#print axioms PaperB.Masked96.bound
#print axioms PaperB.Masked96.find
#print axioms PaperB.Masked96.independent
#print axioms PaperB.Masked96.rare
