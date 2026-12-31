module
public import SecantSites
public import SecantBudget

@[expose] public section

/-! Backwards induction on the number of further restrictions allowed.
    A stage is any family of sets of active sites. Every nonterminal stage
    is checked simultaneously on all attainable components. -/
noncomputable section
open Real
open scoped Classical
namespace Flags.Secant.Chain

variable {Ω T V : Type*} [Fintype Ω]
variable {p : Ω → ℝ} {X : V → Update Ω T} {N : V → Finset V}
variable {J : ℕ} {U : Finset V} {M L : ℕ → ℝ} {B c h : ℝ}

lemma connectedMass_mono {a b : ℝ} (hc : connectedMass p X U a) (h : a ≤ b) :
    connectedMass p X U b :=
  fun i => (Real.exp_le_exp.mpr (neg_le_neg h)).trans (hc i)

theorem backward (stage : ℕ → Finset V → Prop)
    (hp : ∀ i, 0 < p i) (ha : localComm p X N)
    (hatom : ∀ i, exp (-(L J)) ≤ p i)
    (hn : ∀ j, 0 ≤ M j)
    (hr : ∀ j < J, M j = (1+h)*M (j+1) ∧ L (j+1)+2 = L j+c*M (j+1))
    (hnext : ∀ j < J, ∀ U, stage j U → ∀ x ∈ U, ∃ R ⊆ U \ N x, stage (j+1) R)
    (hk : ∀ j < J, ∀ U, stage j U → connectedMass p X U (L j))
    (hm : ∀ j < J, ∀ U, stage j U → ∀ f, c * pair p f (gen p X U f) ≤
      nearby p X U N f + h * mass p (gen p X U f))
    (hstart : stage 0 U) :
    bound p Set.univ (gen p X U) (M 0) (L 0) := by
  let P := fun j => ∀ R, stage j R → bound p Set.univ (gen p X R) (M j) (L j)
  have base : P J := by
    intro R _ f _
    exact (entropy_of_atom_floor hp hatom f).trans
      (le_add_of_nonneg_left (mul_nonneg (hn J) (gen_nn p X R hp f)))
  have step : ∀ j < J, 0 ≤ j → P (j+1) → P j := by
    intro j hj _ ih R hR
    apply one_level hp ha (hn (j+1)) (hr j hj).1 (hr j hj).2
      (hk j hj R hR) (hm j hj R hR)
    intro x hx
    obtain ⟨S,hs,hS⟩ := hnext j hj R hR x hx
    exact ⟨S,hs,ih S hS⟩
  exact (Nat.decreasingInduction' (motive := P) step (Nat.zero_le _) base) U hstart

#print axioms backward

/-- Logarithmic Sobolev via local second moments. The connected mass is
    measured in the original space, including all the restrictions already made.
    A site x retained in U is allowed to have zero rate. -/
theorem schedule_entropy (stage : ℕ → Finset V → Prop)
    (hp : ∀ i, 0 < p i) (ha : localComm p X N)
    (hJ : 0 < J) (hB : 0 ≤ B) (hc : 0 < c) (hh : 0 ≤ h)
    (hatom : ∀ i, exp (-B) ≤ p i)
    (hnext : ∀ j < J, ∀ U, stage j U → ∀ x ∈ U, ∃ R ⊆ U \ N x, stage (j+1) R)
    (hk : ∀ j < J, ∀ U, stage j U → connectedMass p X U (B*j/J))
    (hm : ∀ j < J, ∀ U, stage j U → ∀ f, c * pair p f (gen p X U f) ≤
      nearby p X U N f + h * mass p (gen p X U f))
    (hstart : stage 0 U) (f : Ω → ℝ) :
    entropy p f ≤ Budget.C J B c h * pair p f (gen p X U f) := by
  obtain ⟨M,L,hM,hl,he,hs,h0⟩ := Budget.schedule_exact hJ hB hc hh
  have hb := backward (M := M) (L := L) stage hp ha
    (fun i => he ▸ hatom i) hM (fun j hj => (hs j hj).2) hnext
    (fun j hj R hr => connectedMass_mono (hk j hj R hr) (hs j hj).1) hm hstart
  have hf := hb f (fun _ hi => (hi trivial).elim)
  simpa only [hl, h0, zero_mul, add_zero] using hf

#print axioms schedule_entropy
end Flags.Secant.Chain
