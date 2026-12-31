module
public import Factor118
public import Balls117
public import Window117
public import Decorate117

@[expose] public section

/-! Every valid decoration in the central edge window has approximately uniform centres. No reversal or conditional independence is required. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {V C : Type} [Fintype C] [Fintype V] [Nonempty V] {q d : ℕ}
  {N : C → Finset C} {A D r ε : ℝ}

theorem centre_auto118 (hd : 0 < d) (hA : 0 < A) (hD : 0 < D)
    (hcard : ∀ a, ((N a).card:ℝ) = D)
    {f : V → C × (Fin d → C)} (hv : ∀ v i, (f v).2 i ∈ N (f v).1)
    (hc : close117 N (A*D) (centre115 f) (words115 f) r) (a : C) :
    |centre115 f a - 1/A| ≤ D*r := by
  have hoff := off117 hd (centre_law115 f) (words_law115 f)
    (fun a _ z hz => words_support115 f (E:=fun b w => ∀ i, w i ∈ N b) hv a z hz)
  have hr : ∑ b ∈ N a, centre115 f a * freq (words115 f a) b = centre115 f a := by
    rw [sum_subset (subset_univ (N a)) (fun b _ h => hoff a b h)]
    simpa only [ports_eq115] using ports_sum115 f hd a
  have he : (∑ b ∈ N a, shift117 (A*D) (centre115 f) (words115 f) a b) =
      centre115 f a - 1/A := by
    rw [show 1/A = D*(1/(A*D)) by field_simp]
    simp only [shift117,sum_sub_distrib,hr,sum_const,nsmul_eq_mul,hcard]
  rw [←he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact (sum_le_sum (s:=N a) (fun b h => (hc a b h).le)).trans_eq
    (by rw [sum_const,nsmul_eq_mul,hcard])

theorem line_auto118 (hq : 3 ≤ q) {x : Fin q → ℝ}
    (hx : ∀ i, |x i - 1/(q:ℝ)^2| ≤ r) :
    |(∑ i, x i) - 1/(q:ℝ)| ≤ q*r := by
  have hp : 0 < (q:ℝ) := Nat.cast_pos.mpr (by omega)
  have he : (∑ i, (x i - 1/(q:ℝ)^2)) = (∑ i, x i) - 1/(q:ℝ) := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,
      show (q:ℝ)*(1/(q:ℝ)^2) = 1/(q:ℝ) by field_simp]
  rw [←he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact (sum_le_sum (s:=univ) (fun i _ => hx i)).trans_eq
    (by rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin])

end PaperB.Overlap107
#print axioms PaperB.Overlap107.centre_auto118
#print axioms PaperB.Overlap107.line_auto118
