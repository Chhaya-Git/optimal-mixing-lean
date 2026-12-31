module
public import Empirical115
public import GraphAverage115
public import GraphValid115

@[expose] public section

/-! The mean over uniform simple regular graphs of the number of
isolated colourings with any specified constraint on the class sizes. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {d q m : ℕ}

def away115 (ε : ℝ) (x : Fin q → ℝ) := ∃ i, ε ≤ |x i - 1/(q:ℝ)|

def frozenMass115 (V : Type) [Fintype V] (d q : ℕ)
    (K : (Fin q → ℝ) → Prop) :=
  graphMean115 d (fun (G : Network V) c => frozen115 G c ∧ K (emp115 c))

theorem graph_table115 {A : Type} [Fintype A] (hd : 0 < d)
    (h : Fintype.card V*d = 2*m) (hn : 4*(d+1) ≤ Fintype.card V)
    (e : SlotsBF50.Deals V d m) (P : Network V → (V → A) → Prop)
    (S : Finset (V → A × (Fin d → A)))
    (hr : ∀ σ c, EdgeBL50.Simple (SlotsBF50.source (e.trans σ)) univ →
      P (GraphBM50.network (SlotsBF50.source (e.trans σ))) c → decorate115 e σ c ∈ S) :
    exp (-4*(d:ℝ)^2) * graphMean115 d P ≤
      ∑ f ∈ S, shuffle115 (ports115 f) (opp115 e Prod.swap) := by
  let R := fun (σ : Equiv.Perm (V × Fin d)) (c : V → A) => decorate115 e σ c ∈ S
  refine (graph_transfer115 hd h hn e P R hr).trans_eq ?_
  rw [←realise115 e S]
  refine congrArg (fun t : ℝ => t / Fintype.card (Equiv.Perm (V × Fin d)))
    (sum_congr rfl fun σ _ => ?_)
  apply congrArg Nat.cast
  apply congrArg Finset.card
  ext c
  simp only [mem_filter,R]

theorem graph_frozen_bound115 (h : Fintype.card V*d = 2*m)
    (hn : 4*(d+1) ≤ Fintype.card V) (hq : 3 ≤ q) (hd : q-1 ≤ d)
    (K : (Fin q → ℝ) → Prop) {C : ℝ}
    (hu : ∀ Z ∈ oneFeasible114 d q, K Z.1 → onePhi114 Z.1 Z.2 ≤ C) :
    exp (-4*(d:ℝ)^2) * frozenMass115 V d q K ≤
      penalty115 q d (Fintype.card V) * exp ((Fintype.card V:ℝ)*C) := by
  have hv : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hp : 0 < d := by omega
  let e : SlotsBF50.Deals V d m := Fintype.equivOfCardEq (SlotsBF50.size h)
  let U : Set (OneData114 d q) := {Z | K Z.1}
  let S := singleSet115 V d q U
  let P := fun (G : Network V) (c : V → Fin q) => frozen115 G c ∧ K (emp115 c)
  have ht := graph_table115 hp h hn e P S (fun σ c hs hc =>
    mem_filter.mpr ⟨mem_univ _,(frozen_iff115 e σ hs c).mp hc.1,hc.2⟩)
  exact ht.trans (single_count115 e hp (U:=U) hu)

theorem graph_first115 (h : Fintype.card V*d = 2*m)
    (hn : 4*(d+1) ≤ Fintype.card V) (hq : 3 ≤ q) (hd : q-1 ≤ d) :
    exp (-4*(d:ℝ)^2) * graphMean115 d (frozen115 (V:=V) (q:=q)) ≤
      penalty115 q d (Fintype.card V) * exp ((Fintype.card V:ℝ)*Draw84.rate d q) := by
  have ht := graph_frozen_bound115 h hn hq hd (fun _ => True)
    (C:=Draw84.rate d q) (fun _ hz _ => (one_from_feasible114 hq hd hz).upper)
  simpa only [frozenMass115,and_true] using ht

theorem graph_off115 (h : Fintype.card V*d = 2*m)
    (hn : 4*(d+1) ≤ Fintype.card V) (hq : 3 ≤ q) (hd : q-1 ≤ d)
    {ε : ℝ} (he : 0 ≤ ε) :
    exp (-4*(d:ℝ)^2) * frozenMass115 V d q (away115 ε) ≤
      penalty115 q d (Fintype.card V) *
        exp ((Fintype.card V:ℝ)*(Draw84.rate d q - (d:ℝ)/(2*(1-1/(q:ℝ)))*ε^2)) :=
  graph_frozen_bound115 h hn hq hd (away115 ε)
    (fun _ hz hbad => (one_from_feasible114 hq hd hz).outside he hbad)

theorem graph_event115 (h : Fintype.card V*d = 2*m)
    (hn : 4*(d+1) ≤ Fintype.card V) (hq : 3 ≤ q) (hd : q-1 ≤ d) :
    exp (-4*(d:ℝ)^2) * EnsembleY50.uniform d
      (fun G : Network V => ∃ c : V → Fin q, frozen115 G c) ≤
      penalty115 q d (Fintype.card V) * exp ((Fintype.card V:ℝ)*Draw84.rate d q) :=
  (mul_le_mul_of_nonneg_left (exists_le_mean115 _ (frozen115 (q:=q))) (exp_pos _).le).trans
    (graph_first115 h hn hq hd)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.graph_table115
#print axioms PaperB.Overlap107.graph_frozen_bound115
#print axioms PaperB.Overlap107.graph_first115
#print axioms PaperB.Overlap107.graph_off115
#print axioms PaperB.Overlap107.graph_event115
