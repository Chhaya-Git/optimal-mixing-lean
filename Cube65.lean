module
public import Sharp65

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

/-- Rounding a single affine inequality on the cube. -/
lemma cube (f y : V → ℝ) (hy : ∀ z, 0 ≤ y z) (hy' : ∀ z, y z ≤ 1)
    (e : ∀ B : Finset V, ∑ x ∈ B, f x ≤ a) :
    ∑ x, f x * y x ≤ a := by
  refine le_trans ?_ (e (univ.filter fun x => 0 ≤ f x))
  rw [sum_filter]
  refine sum_le_sum fun x _ => ?_
  split
  · exact mul_le_of_le_one_right (by assumption) (hy' x)
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hy x)

lemma adj_counts (G : Network V) (S : Finset V) (y : V → ℝ) :
    ∑ x ∈ S, ∑ z ∈ G.nb x, y z = ∑ z, CutsC50.count G S z * y z := by
  simp_rw [← Fintype.sum_ite_mem _ y]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [←sum_filter, sum_const,nsmul_eq_mul]
  have h : S.filter (fun x => z ∈ G.nb x) = G.nb z ∩ S := by
    ext x; simp [G.sym x z,and_comm]
  rw [h]; rfl

def Test (G : Network V) (r R : ℝ) :=
  ∀ S T : Finset V, |CutsC50.edges G S T - S.card*(r*T.card)| ≤
    S.card*(r*T.card)/4 + R*(S.card+T.card)

lemma box (e : Test G r R) : Cuts G r R := by
  intro S y hy hy'
  rw [adj_counts]
  unfold Test CutsC50.edges at e
  have a := cube (fun z => CutsC50.count G S z - (5/4*S.card*r+R)) y hy hy' (a:=R*S.card)
    (by intro B; rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
        linarith only [(abs_le.mp (e S B)).2])
  have b := cube (fun z => (3/4*S.card*r-R) - CutsC50.count G S z) y hy hy' (a:=R*S.card)
    (by intro B; rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
        linarith only [(abs_le.mp (e S B)).1])
  simp only [sub_mul,sum_sub_distrib,←mul_sum] at a b
  rw [abs_le]
  constructor <;> linarith only [a,b]
#print axioms box

end Stable65
