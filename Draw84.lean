module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
noncomputable section

/- Lean caches the auxiliary proofs for real numerals within one module.
Give the repeated witnesses stable names on both sides of the comparison. -/
namespace PaperB.ComparedNumerals
scoped instance (priority := high) two : Nat.AtLeastTwo 2 := ⟨by decide⟩
scoped instance (priority := high) four : Nat.AtLeastTwo 4 := ⟨by decide⟩
scoped instance (priority := high) ten : Nat.AtLeastTwo 10 := ⟨by decide⟩
end PaperB.ComparedNumerals

namespace PaperB.Draw84
open Finset Real
/-- Probability of hitting all of m required names in d trials, each
required name having probability x on every draw. -/
def cover (x : ℝ) : ℕ → ℕ → ℝ
  | 0, m => if m = 0 then 1 else 0
  | _+1, 0 => 1
  | d+1, m+1 => (1 - ((m:ℝ)+1)*x)*cover x d (m+1) +
                        ((m:ℝ)+1)*x*cover x d m

def p (d k : ℕ) := cover (1 / (k:ℝ)) d k

open scoped PaperB.ComparedNumerals in
def rate (d q : ℕ) := log (q:ℝ) + (d:ℝ)/2 * log (1-1/(q:ℝ)) + log (p d (q-1))
end PaperB.Draw84
