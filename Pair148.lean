module
public import Main147

@[expose] public section

/-! A direct first-moment estimate for the unweighted number of proper colourings, with arbitrary colour-class sizes. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter EnsembleY50 SlotsBF50 GraphBM50
variable {d n q m : ℕ}

theorem distinct148 {p : Fin q → ℝ} (hp : DrawO50.Law p) (hq : 0 < q) :
    0 ≤ MatchBF50.total (· ≠ ·) p ∧ MatchBF50.total (· ≠ ·) p ≤ 1 - 1/(q:ℝ) := by
  constructor
  · unfold MatchBF50.total
    apply sum_nonneg
    intro i _
    split
    · exact mul_nonneg (hp.1 _) (hp.1 _)
    exact le_rfl
  have hd : (∑ i : Fin q, (p i)^2) ≥ 1/(q:ℝ) := by
    have h := sum_nonneg (s:=univ) (fun i _ => sq_nonneg (p i - 1/(q:ℝ)))
    simp only [sub_sq,sum_add_distrib,sum_sub_distrib,←sum_mul,←mul_sum,hp.2,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    have he : (q:ℝ)*(1/(q:ℝ))^2 = 1/(q:ℝ) := by field_simp
    linarith only [h,he]
  suffices he : MatchBF50.total (· ≠ ·) p + (∑ i : Fin q, (p i)^2) = 1 by
    linarith only [he,hd]
  unfold MatchBF50.total
  rw [Fintype.sum_prod_type,←sum_add_distrib]
  refine (sum_congr rfl (g:=p) ?_).trans hp.2
  intro i _
  calc
    _ = ∑ j, p i * p j := by
      rw [←sum_erase_add _ _ (mem_univ i),←sum_erase_add _ (fun j => p i*p j) (mem_univ i)]
      simp only [ne_eq,not_true_eq_false,↓reduceIte,add_zero,sq]
      exact congrArg (· + p i * p i) (sum_congr rfl (fun j hj =>
        ite_eq_left (mem_erase.mp hj).1.symm))
    _ = p i := by rw [←mul_sum,hp.2,mul_one]

theorem single148 (hd : 0 < d) (hq : 2 ≤ q) (hn : 4*(d+1) ≤ n)
    (h : n*d = 2*m) (f : Fin n → Fin q) :
    uniform d (fun G : Network (Fin n) => G.proper f) ≤
      exp (4*(d:ℝ)^2) * (exp (budget (Fin q) m) * (1-1/(q:ℝ))^m) := by
  have h' : Fintype.card (Fin n)*d = 2*m := by simpa using h
  have hp : 0 < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  have hm : 0 < m := by have := Nat.mul_pos hp hd; omega
  have ht := SimpleBM50.conditioning hd h' (by simpa using hn)
    (fun G : Network (Fin n) => G.proper f)
  rw [neg_mul,exp_neg,inv_mul_le_iff₀ (exp_pos _)] at ht
  have hw := distinct148 (ModeBE50.law (HistBE50.total f) hp) (by omega)
  refine ht.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
  refine le_trans ?_ ((MatchBF50.upper (· ≠ ·) f h' hm).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.1 hw.2 _) (exp_pos _).le))
  apply deals_mono145
  intro e he j
  exact he.2 _ _ ((EdgeBL50.adjacent he.1).mpr ⟨(j,false),rfl,rfl⟩)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.distinct148
#print axioms PaperB.Overlap107.single148
