module
public import Centres65

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Stable65
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}


open Weight60 Trim59 Free45
variable {G N : Network V} {D : V → Finset V} {h z H d : ℝ}
    {X : Finset V} {p f K : V → ℝ}

open Rows63 Pale61 Cut62
variable {a w u r ℓ m C₀ P R t j : ℝ}

open Raise58 Next57 Lift52 Independent44
variable {C : Type*} {A : V → Finset C} {i : C} {t₀ : LState (cut G X) A} {b : ℝ}

/-- Large star marginals on a linear set, with explicit numerical allowances. -/
def Large (S : Finset V) (X : Finset V) (d a H : ℝ) (p : V → ℝ) :=
  Disjoint S X ∧ ∃ t z : ℝ,
    0 < t ∧ 0 ≤ z ∧ H ≤ t*z ∧
    3*t ≤ d/(Fintype.card V:ℝ)*S.card ∧
    100*d*S.card+t*(2*2*Fintype.card V) ≤ (a-X.card)*t^2 ∧
    ∀ y ∈ S, z ≤ p y

theorem rich (g : Directed (cut G X) N D 2) (spec : Centred45.residual G d)
    (k : regular (cut G X) N) (hb : 0 < b) (s : Space i t₀)
    {S : Finset V} (p : Large S X d a H (fun y => Local56.P b y s)) :
    ∃ Y : Finset V, (Y.card : ℝ) ≤ a ∧ ∀ x ∉ Y, H ≤ M N b x s := by
  obtain ⟨hs,t,z,ht,hz,hH,hm,hv,hu⟩ := p
  obtain ⟨Y,hy,h₁⟩ := centres S hs spec g (by norm_num) ht hm hv
  refine ⟨Y,hy,fun x hx => ?_⟩
  refine le_trans hH ((mul_le_mul_of_nonneg_right (h₁ x hx) hz).trans ?_)
  unfold CutsC50.count
  rw [← nsmul_eq_mul,←sum_const]
  refine le_trans (sum_le_sum (fun y h => hu y (mem_inter.mp h).2)) ?_
  exact le_trans (sum_le_sum_of_subset_of_nonneg inter_subset_left
    (fun y _ _ => nnP hb y s)) (sum_bound k hb x s)
#print axioms rich

end Stable65
