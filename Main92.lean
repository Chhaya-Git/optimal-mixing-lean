module
public import Paper92

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Tables92
open Real Finset Penalty87 EnsembleY50
variable {V : Type*} [Fintype V]

/-- Finite version of the second counting conclusion for all deletions at a
given palette. The scale hypotheses are listed in Profile92. -/
theorem lemma_count_b {d q : ℕ} {C₀ K f : ℝ}
    (hd : 16 ≤ d) (hn : (d:ℝ)^3 ≤ Fintype.card V) (hm : Even (Fintype.card V*d))
    (hq : 2 ≤ q) (hqd : q ≤ d) (hc : C₀/log d ≤ 1/2)
    (h : Scale d ((d:ℝ)/q) (log d) K f) :
    uniform d (fun G : Network V => ¬ countB q (log d) C₀ K f G) ≤
      q*exp (-(Fintype.card V:ℝ)*log d) := by
  have hd' : (16:ℝ) ≤ d := by exact_mod_cast hd
  have hp : (0:ℝ) < d := by linarith
  have hv : (0:ℝ) < Fintype.card V := (pow_pos hp _).trans_le hn
  let _ : Nonempty V := Fintype.card_pos_iff.mp (Nat.cast_pos.mp hv)
  let bad (j : ℕ) (G : Network V) :=
    ¬ manyChoices d ((d:ℝ)/q) (log d) K f (none : Option (Fin (q-j))) G
  have he (G : Network V) (hf : ¬ countB q (log d) C₀ K f G) :
      ∃ j ∈ range (deletionLimit q), bad j G := by
    by_contra! hno
    apply hf
    exact to_countB hq h.hf hc G (fun j hj => not_not.mp (hno j hj))
  have hb (j : ℕ) : uniform d (bad j) ≤ exp (-(Fintype.card V:ℝ)*log d) := by
    apply choices hd hn hm rfl _ h
    rw [Fintype.card_option,Fintype.card_fin, two_mul,exp_add,exp_log hp]
    have hle : (((q-j)+1:ℕ):ℝ) ≤ (d:ℝ)+1 := by exact_mod_cast (by omega : q-j+1 ≤ d+1)
    nlinarith only [hd',hle]
  apply (UnionH50.union d (range (deletionLimit q)) bad he).trans
  apply (sum_le_sum fun j _ => hb j).trans
  rw [sum_const,card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by unfold deletionLimit; omega)) (exp_pos _).le

end PaperB.Tables92
#print axioms PaperB.Tables92.lemma_count_b
