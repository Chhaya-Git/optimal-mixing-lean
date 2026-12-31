module
public import ReduceP50

@[expose] public section

/-! Uniform directed lower cut estimate outside a single exceptional event. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 EnsembleY50 ScopeH50 CutsC50
open GraphY50 EdgesT50
namespace PairsP50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {G : Network V} {A B : Finset V} {D : Links V}
  {d n m : ℕ} {ℓ p a b u t : ℝ}

open ReduceP50 SmallP50

def failure (G : Network V) (ℓ : ℝ) :=
  Centred45.residual G (exp ℓ) ∧ ¬Lower G ℓ 1024

variable (H : Data (Fintype.card V) d ℓ)
include H

lemma witness (h : failure G ℓ) :
    ∃ A B : Finset V, fits (Fintype.card V) d ℓ A.card B.card ∧ low A B d ℓ G := by
  obtain ⟨hs,hf⟩ := h
  unfold Lower at hf
  push Not at hf
  obtain ⟨A,B,hf⟩ := hf
  rw [H.log] at hf hs
  have hn := H.hn
  have he : low A B d ℓ G := by
    unfold low
    field_simp
    linarith only [hf]
  exact ⟨A,B,necessary H hs he,he⟩

theorem probability :
    uniform d (fun G : Network V => failure G ℓ) ≤ exp (-size (Fintype.card V) d ℓ) := by
  refine le_trans (WitnessH50.pair (t:=-3*size (Fintype.card V) d ℓ) (x:=ℓ) (y:=ℓ)
    (P:=fun A B => fits (Fintype.card V) d ℓ A.card B.card)
    (f:=fun A B => low A B d ℓ) (fun _ => witness H) ?_) (exp_le_exp.mpr (by linarith [H.price]))
  intro A B h
  refine (TailP50.bound H h.1).trans (exp_le_exp.mpr ?_)
  linarith only [h.2,H.size_one]

end PairsP50
#print axioms PairsP50.witness
#print axioms PairsP50.probability
