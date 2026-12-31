module
public import Indicator65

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

theorem centres (S : Finset V) (hs : Disjoint S X) (spec : Centred45.residual G d)
    (g : Directed (cut G X) N D h) (hh : 0 ≤ h)
    (ht : 0 < t) (hm : 3*t ≤ d/(Fintype.card V:ℝ)*S.card)
    (price : 100*d*S.card + t*(2*h*Fintype.card V) ≤ (a-X.card)*t^2) :
    ∃ Y : Finset V, (Y.card : ℝ) ≤ a ∧ ∀ x ∉ Y, t ≤ CutsC50.count N S x := by
  let Y := univ.filter fun x => x ∉ X ∧ CutsC50.count N S x < t
  let c := d/(Fintype.card V:ℝ)*S.card
  let m := lostMass (cut G X) N S
  have mn (x : V) : 0 ≤ m x := by
    exact sub_nonneg.mpr (Nat.cast_le.mpr
      (card_le_card (inter_subset_inter (g.keep x) (Subset.refl _))))
  let f := fun x => (CutsC50.count G S x - c)^2+t*m x
  have fn (x : V) : 0 ≤ f x := add_nonneg (sq_nonneg _) (mul_nonneg ht.le (mn _))
  have ge (x : V) (hx : x ∈ Y) : t^2 ≤ f x := by
    obtain ⟨hu,hr⟩ := (mem_filter.mp hx).2
    have b : m x = CutsC50.count G S x - CutsC50.count N S x := by
      unfold m lostMass; rw [unchanged S hs hu]
    unfold f
    by_cases p : t ≤ m x
    · rw [sq]
      exact le_add_of_nonneg_of_le (sq_nonneg _) (mul_le_mul_of_nonneg_left p ht.le)
    have k : t ≤ c - CutsC50.count G S x := by unfold c; linarith only [hm,hr,b,p]
    have l := pow_le_pow_left₀ ht.le k 2
    rw [sub_sq_comm] at l
    exact l.trans (le_add_of_nonneg_right (mul_nonneg ht.le (mn x)))
  have cost : (Y.card:ℝ)*t^2 ≤ (a-X.card)*t^2 := by
    rw [← nsmul_eq_mul,←sum_const]
    refine (sum_le_sum ge).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun z _ _ => fn z)).trans ?_)
    unfold f
    rw [sum_add_distrib,←mul_sum]
    exact (add_le_add (discrete G S spec) (mul_le_mul_of_nonneg_left
      (sparse_lost g hh S) ht.le)).trans price
  refine ⟨X ∪ Y, ?_, fun x hx => le_of_not_gt (fun k => hx (mem_union_right X
    (mem_filter.mpr ⟨mem_univ _, fun e => hx (mem_union_left _ e),k⟩)))⟩
  have hx : ((X ∪ Y).card : ℝ) ≤ X.card+(Y.card:ℝ) := by exact_mod_cast card_union_le _ _
  linarith only [hx,le_of_mul_le_mul_right cost (by positivity : 0 < t^2)]
#print axioms centres

end Stable65
