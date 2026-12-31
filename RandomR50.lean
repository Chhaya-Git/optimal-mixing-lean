module
public import ScheduleR50

@[expose] public section

/-! An exceptional set for the whole grid. Any deterministic
conclusion that uses the ambient product bounds can be transferred
outside this single event. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 PlanE50
open EdgesT50 ExposeT50 MissT50 HolesT50
namespace RandomR50
set_option maxHeartbeats 1500000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
  {T W : Finset V} {m M q : ℕ} {u p r z d H A R : ℝ} {v y : V} {s t : Sample V}

open ScheduleR50 BoundsE50
variable [Nonempty V] {p₀ ℓ b : ℝ} {k₀ k N : ℕ}

def failure (G : Network V) (C : Type*) [Fintype C] (M k₀ k N : ℕ) (d p₀ ℓ b : ℝ) :=
  Centred45.residual G d ∧ Poor G C p₀ k₀ ∧ ¬Bounds G C p₀ ℓ b M k₀ k N

def error (n N : ℕ) (d : ℝ) := ((N:ℝ)+2)*SmallR50.margin n d

variable (L : Schedule (Fintype.card V) (Fintype.card C) M k₀ k N d p₀ ℓ b)
include L

theorem exception :
    prob (d/Fintype.card V) (fun s : Sample V => failure (graph s) C M k₀ k N d p₀ ℓ b) ≤
      error (Fintype.card V) N d := by
  obtain ⟨A,R,hA,_⟩ := L.fixed
  have hp := div_nonneg hA.degree (Nat.cast_nonneg (Fintype.card V))
  refine le_trans (TrialsT50.union hp hA.density.le (range (N+2))
    (f:=fun i s => issue (graph s) C M k₀ k d p₀ ℓ b i) ?_) ?_
  · rintro s ⟨hs,he,hb⟩
    by_contra! h
    exact hb (ScheduleR50.bounds L hs he h)
  exact (sum_le_sum (level L)).trans_eq (by rw [sum_const,nsmul_eq_mul,card_range]; simp [error])

theorem transfer {Q : Network V → Prop}
    (h : ∀ G, Q G → Centred45.residual G d ∧ Poor G C p₀ k₀ ∧ ¬Bounds G C p₀ ℓ b M k₀ k N) :
    prob (d/Fintype.card V) (fun s : Sample V => Q (graph s)) ≤
      error (Fintype.card V) N d := by
  obtain ⟨A,R,hA,_⟩ := L.fixed
  have hp := div_nonneg hA.degree (Nat.cast_nonneg (Fintype.card V))
  refine le_trans ?_ (exception L)
  apply BitsT50.mono hp hA.density.le
  intro s
  by_cases hs : Q (graph s)
  · exact le_of_eq ((ind_pos hs).trans (ind_pos
      (show failure (graph s) C M k₀ k N d p₀ ℓ b from h _ hs)).symm)
  rw [ind_neg hs]
  exact ind_nonneg _

end RandomR50
#print axioms RandomR50.exception
#print axioms RandomR50.transfer
