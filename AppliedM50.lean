module
public import ChoicesM50

@[expose] public section

/-! Explicit finite errors for the two fixed thresholds and a transfer to the sparsity assumption in the dynamics. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 EnsembleY50 ScopeH50 CutsC50
open IncludeI50 SpansI50
namespace AppliedM50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {G : Network V} {A B : Finset V}
  {d n m h s j : ℕ} {ℓ p a b u t : ℝ}

open SparseM50 DensityM50 ChoicesM50

variable (H : Data (Fintype.card V) d ℓ)
include H

theorem two :
    uniform d (fun G : Network V => ¬small 4 (1/(d:ℝ)^3) G) ≤
      2*(d:ℝ)^3/Fintype.card V := by
  refine (SparseM50.probability (Nat.cast_pos.mp H.hd) (TinyM50.order H)
    (TinyM50.two H) (by decide : 2*2 ≤ 4)).trans_eq ?_
  have hd := H.hd
  have hn := H.hn
  field_simp

theorem six :
    uniform d (fun G : Network V => ¬small 12 (1/(d:ℝ)^2) G) ≤
      2*(d:ℝ)^2/Fintype.card V := by
  refine (SparseM50.probability (Nat.cast_pos.mp H.hd) (TinyM50.order H)
    (TinyM50.six H) (by decide : 2*6 ≤ 12)).trans_eq ?_
  have hd := H.hd
  have hn := H.hn
  field_simp

omit H in
theorem transfer {J : ℕ} (hu : small (2*threshold ℓ) (fraction d ℓ) G)
    (hs : (↑(4*m*(J-1):ℕ):ℝ) ≤ (Fintype.card V:ℝ)*fraction d ℓ)
    (hh : 2*threshold ℓ ≤ h) (A : Finset V)
    (hA : A.card ≤ 4*m*(J-1)) (hn : A.Nonempty) :
    G.incid A < h*A.card :=
  lt_of_lt_of_le (hu A ((Nat.cast_le.mpr hA).trans hs) hn) (Nat.mul_le_mul_right _ hh)

end AppliedM50
#print axioms AppliedM50.two
#print axioms AppliedM50.six
#print axioms AppliedM50.transfer
