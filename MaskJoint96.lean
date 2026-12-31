module
public import MaskRegular96
public import SpectrumBX50

@[expose] public section

/-! Count the spectral exceptional graph once for the whole family. -/
noncomputable section
open scoped Classical
namespace PaperB.Masked96
open Finset Real EnsembleY50 PlanE50 OuterR50 Rare44
variable {V C I : Type*} [Fintype V] {d : ℕ}

/-- Uniform bound on all masked plans at a given scale. -/
def Controlled (G : Network V) (C : Type*) [Fintype C] (m : ℕ) (r H z : ℝ) :=
  ∀ (S : Finset V) (P : Plan (Free45.cut G Sᶜ) C), P.extra = ∅ →
    ((frozen P m).card:ℝ) ≤ r →
      mass (WitnessR50.low P m z) ≤ H*Fintype.card V

theorem joint (hd : 1 < d) (hl : 10^36 ≤ log (d:ℝ))
    (hm : Even (Fintype.card V*d)) (hn : (d:ℝ)^6*log d ≤ Fintype.card V)
    (J : Finset I) (p k : I → ℕ) (r H z : I → ℝ)
    (hp : ∀ j ∈ J, p j ≤ d)
    (L : ∀ j ∈ J, ScheduleR50.rule (Fintype.card V) (p j) (k j) d (r j) (H j) (z j)) :
    uniform d (fun G : Network V =>
      ¬(Centred45.residual G d ∧
        ∀ j ∈ J, Controlled G (Fin (p j)) (k j) (r j) (H j) (z j))) ≤
      8*(d:ℝ)^3/Fintype.card V + J.card*exp (-2*Fintype.card V*log d) := by
  have hd' : (1:ℝ) < d := by exact_mod_cast hd
  have hg : 16 ≤ d := by
    exact_mod_cast (show (16:ℝ) ≤ d by
      linarith only [hl,log_le_sub_one_of_pos (zero_lt_one.trans hd')])
  have hs : (d:ℝ)^6 ≤ Fintype.card V :=
    (le_mul_of_one_le_right (by positivity) (by linarith only [hl])).trans hn
  have hv : d < Fintype.card V := Nat.cast_lt.mp
    ((pow_one (d:ℝ)).symm.trans_lt
      ((pow_lt_pow_right₀ hd' (by decide : 1 < 6)).trans_le hs))
  refine (UnionH50.two d ?_).trans (add_le_add
    (SpectrumBX50.direct (exp_log (zero_lt_one.trans hd')) hl hs hm)
    (family hg hv hm J p k r H z hp L))
  intro G h
  by_cases hs : Centred45.residual G d
  · right
    by_contra! hbad
    exact h ⟨hs,fun j hj => bound hs (hbad j hj)⟩
  exact Or.inl hs

end PaperB.Masked96
#print axioms PaperB.Masked96.joint
