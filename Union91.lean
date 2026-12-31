module
public import Combine91

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Penalty87
open Finset Real EnsembleY50
variable {V α : Type*} [Fintype V] [Fintype α] [DecidableEq α] [Nonempty V]
    {d M Q m : ℕ} {ℓ C₀ B z : ℝ}

/-- All partial colourings with this palette, all exterior sets,
all proposed flags and test sets. No enumeration of exceptional sets. -/
theorem CountSetup.all_profiles (a : CountSetup V α d M Q m ℓ C₀ B z) (blank : α) :
    uniform d (counted (V:=V) d Q m ℓ C₀ B z blank) ≤
      exp (overhead V α d M + 3*(Fintype.card V:ℝ)*exp (-(3*ℓ)) + 11*ℓ*z -
        (4/5)*(Fintype.card V:ℝ)/((Q:ℝ)+1)) := by
  let A := fun (c : V → α) (F : Finset V) (G : Network V) =>
    Admissible Q m ℓ C₀ B z c blank F ∧
      truncatedEvent d c blank F (firstSize c blank F z) (2*B*F.card) ℓ G
  have ha : 2 ≤ Fintype.card α := by rw [a.palette]; omega
  have hb (c : V → α) (F : Finset V) :
      uniform d (A c F) ≤ exp (beforeUnion V α d M Q ℓ z) *
        dataWeight blank (3*ℓ) c * exp (-(3*ℓ)*F.card) := by
    by_cases adm : Admissible Q m ℓ C₀ B z c blank F
    · simpa [A,adm] using a.local_weight c blank F adm
    · rw [data_weight_eq c blank _ a.active_real.1]
      have h : uniform d (A c F) = 0 := by simp [uniform,A,adm]
      rw [h]
      positivity
  refine (data_union d blank (3*ℓ) ha _ A (fun _ h => h) (exp_pos _).le hb).trans_eq ?_
  rw [← exp_add,beforeUnion]
  congr 1
  ring

/-- The three remaining finite error terms cost at most 3n/(10q). -/
theorem CountSetup.exponential (a : CountSetup V α d M Q m ℓ C₀ B z) (blank : α)
    (hn : 1040*(d : ℝ)^2*(1 + log (2*(Fintype.card V : ℝ)*d + 1)) *
      ((Q : ℝ)+1) ≤ Fintype.card V)
    (hl : 30*((Q:ℝ)+1)*exp (-(3*ℓ)) ≤ 1)
    (hz : 110*ℓ*z*((Q:ℝ)+1) ≤ Fintype.card V) :
    uniform d (counted (V:=V) d Q m ℓ C₀ B z blank) ≤
      exp (-(Fintype.card V:ℝ)/(2*((Q:ℝ)+1))) := by
  have hd : 1 ≤ d := by have := a.large; have := a.maxQ; omega
  have hp : Fintype.card α ≤ 2*d := by
    rw [a.palette]
    have := a.large
    have := a.maxQ
    have := a.shrink
    omega
  have ho := overhead_small hd hp a.edges hn
  have hq : 0 < (Q:ℝ)+1 := by positivity
  apply (a.all_profiles blank).trans
  apply exp_le_exp.mpr
  field_simp at ho ⊢
  linarith only [ho,hz,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))]

end PaperB.Penalty87
#print axioms PaperB.Penalty87.CountSetup.all_profiles
#print axioms PaperB.Penalty87.CountSetup.exponential
