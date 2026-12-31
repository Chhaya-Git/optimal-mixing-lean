module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Factorial.Basic

/-! Graph-independent bounds for the functional inequalities and mixing time.
Use the same Mathlib imports as the independent statement so the scalar
formulas elaborate before any of the graph development is imported. -/
@[expose] public section
noncomputable section
open scoped Classical
open Real Finset Filter

namespace PaperB.Results110

def coefficient (d : ℕ) : ℝ :=
  (10 : ℝ) ^ (12 : ℕ) * (d : ℝ) ^ (3 : ℕ) * (Real.log (d : ℝ)) ^ (11 : ℕ)

def time (d n : ℕ) (η : ℝ) : ℝ :=
  (10 : ℝ) ^ (14 : ℕ) * (n : ℝ) *
    ((d : ℝ) ^ (3 : ℕ) * (Real.log (d : ℝ)) ^ (11 : ℕ) * Real.log (n : ℝ) + Real.log (1 / η))

def timeCoefficient (d : ℕ) : ℝ :=
  (10 : ℝ) ^ (14 : ℕ) * (d : ℝ) ^ (3 : ℕ) * (Real.log (d : ℝ)) ^ (11 : ℕ)

end PaperB.Results110
