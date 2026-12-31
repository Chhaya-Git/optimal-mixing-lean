module
public import ConditionY50

@[expose] public section

/-! The product tests and their mixing consequence on uniform
labelled regular graphs. The bound is only for failure of the
displayed implications. -/
noncomputable section
open scoped Classical
open Finset Real PaperB
namespace PaperB.Network
set_option maxHeartbeats 1400000
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V]
  {p₀ ℓ B₀ : ℝ} {m J M d k₀ k N : ℕ}

omit [Nonempty V] in
theorem conditional (hd : 16 ≤ d) (hn : d < Fintype.card V) (hm : Even (Fintype.card V*d))
    (Q : Network V → Prop)
    (h : ExposeT50.prob ((d:ℝ)/Fintype.card V) (fun s => Q (EdgesT50.graph s)) ≤
      RandomR50.error (Fintype.card V) N d) :
    EnsembleY50.uniform d Q ≤ ((N:ℝ)+2)/(d:ℝ)^(2*Fintype.card V) := by
  refine (ConditionY50.transfer hd hn hm Q).trans
    ((mul_le_mul_of_nonneg_left h (exp_pos _).le).trans_eq ?_)
  unfold RandomR50.error SmallR50.margin
  rw [mul_left_comm,← exp_add,
    show 3*(Fintype.card V:ℝ)*log d + -5*Fintype.card V*log d =
      -(((2*Fintype.card V:ℕ):ℝ)*log d) by push_cast; ring,
    exp_neg,exp_nat_mul,exp_log (Nat.cast_pos.mpr (show 0 < d by omega)),div_eq_mul_inv]

theorem regular_exposure (hd : 16 ≤ d) (hn : d < Fintype.card V) (hm : Even (Fintype.card V*d))
    (L : ScheduleR50.Schedule (Fintype.card V) (Fintype.card C) M k₀ k N d p₀ ℓ B₀) :
    EnsembleY50.uniform d (fun G : Network V =>
      RandomR50.failure G C M k₀ k N d p₀ ℓ B₀) ≤
      ((N:ℝ)+2)/(d:ℝ)^(2*Fintype.card V) :=
  conditional hd hn hm _ (RandomR50.exception L)

variable [Nonempty C]

theorem regular_mixing (hd : 16 ≤ d) (hn : d < Fintype.card V) (hm : Even (Fintype.card V*d))
    (hℓ : exp ℓ = (d:ℝ))
    (L : ScheduleR50.Schedule (Fintype.card V) (Fintype.card C)
      (2*m*(J-1)) k₀ k N (exp ℓ) p₀ ℓ B₀) :
    EnsembleY50.uniform d (fun G : Network V => ¬G.implication C p₀ ℓ B₀ m J k₀ k N) ≤
      ((N:ℝ)+2)/(d:ℝ)^(2*Fintype.card V) := by
  have ht := independent_edges L
  rw [hℓ] at ht
  exact conditional hd hn hm _ ht

end PaperB.Network
#print axioms PaperB.Network.conditional
#print axioms PaperB.Network.regular_exposure
#print axioms PaperB.Network.regular_mixing
