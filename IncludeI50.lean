module
public import SpansI50

@[expose] public section

/-! Small-set estimate in terms of the fraction of vertices selected. -/
noncomputable section
open scoped Classical
open Finset Real PaperB EdgesT50 GraphY50 DegreeY50 SliceY50
namespace IncludeI50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {D F : Links V} {G : Network V}
  {T A B : Finset V} {a b x y z w v : V} {d n : ℕ}

open EnsembleY50 SpansI50
variable {s j : ℕ}

def bracket (d j : ℕ) (u : ℝ) := exp 1/u * (2*exp 1*d*u/j)^j

lemma arithmetic (hn : 0 < n) (hs : 0 < s) (hj : 0 < j) :
    (exp 1*n/(s:ℝ))^s * (2*exp 1*d*(s:ℝ)^2/(n*(↑(j*s):ℝ)))^(j*s) =
      bracket d j ((s:ℝ)/n)^s := by
  rw [bracket,mul_pow,pow_mul,Nat.cast_mul]
  congr 2
  · field_simp
  congr 1
  field_simp

theorem bound (hd : 0 < d) (hn : 8*(d+1) ≤ Fintype.card V)
    (hs : 0 < s) (hj : 0 < j) (hm : 4*(j*s) ≤ Fintype.card V*d) :
    uniform d (spans (V:=V) s (j*s)) ≤ bracket d j ((s:ℝ)/Fintype.card V)^s :=
  (SpansI50.bound hd hn hs (Nat.mul_pos hj hs) hm).trans_eq (arithmetic (by omega) hs hj)

end IncludeI50
#print axioms IncludeI50.bound
