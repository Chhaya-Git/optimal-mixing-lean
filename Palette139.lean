module
public import TV139

@[expose] public section

/-! Common explicit total variation guarantee for both rapid regimes, including unbounded palettes. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Results110
variable {V : Type} [Fintype V] {G : Network V} {d n k q : ℕ} {η : ℝ}

def tvTime139 (d n : ℕ) (η : ℝ) :=
  max (timeCoefficient d) ((d:ℝ)+1) * n * log ((n:ℝ)/η)

open scoped PaperB.ComparedNumerals in
def mixes139 (G : Network V) (d q : ℕ) : Prop :=
  Nonempty (G.State (Fin q)) ∧
  (∀ s t : G.State (Fin q), Relation.ReflTransGen (G.move univ) s t) ∧
  ∀ η : ℝ, 0 < η → η ≤ 1/2 → ∀ k : ℕ, tvTime139 d (Fintype.card V) η ≤ k →
    ∀ s : G.State (Fin q), ∀ A : Finset (G.State (Fin q)),
      |G.heat^[k] (flag139 A) s - ∑ t ∈ A, G.uniform t| ≤ η

theorem common139 (hn : 0 < n) (he : 0 < η) (hu : η ≤ 1/2)
    {c : ℝ} (hc : c ≤ max (timeCoefficient d) ((d:ℝ)+1)) :
    c * n * log ((n:ℝ)/η) ≤ tvTime139 d n η := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hl := log_nonneg ((one_le_div he).mpr (by linarith only [hn',hu] : η ≤ n))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)) hl

theorem time_large139 (hn : 0 < n) (he : 0 < η) (hu : η ≤ 1/2)
    (hk : tvTime139 d n η ≤ k) : error139 d n k ≤ η := by
  have ht := (common139 hn he hu (le_max_right _ _)).trans hk
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have h : log ((n:ℝ)/η) ≤ k / (((d:ℝ)+1)*n) :=
    (le_div_iff₀ (by positivity : 0 < ((d:ℝ)+1)*n)).mpr ((mul_comm _ _).trans_le ht)
  rw [error139,neg_div]
  apply le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg h)) hn'.le)
  rw [exp_neg,exp_log (by positivity),inv_div,mul_div_cancel₀ _ hn'.ne']

theorem palette139 (hr : ∀ x, (G.nb x).card = d) (hn : 0 < Fintype.card V)
    (h : mainSide d G) (hq : Q d q ∨ 2*d < q) : mixes139 G d q := by
  rcases hq with hq|hq
  · obtain ⟨hne,hc,_,_,ht⟩ := h q hq
    refine ⟨hne,hc,fun η he hu k hk => variation139 he.le (ht η he hu k (Or.inr ?_))⟩
    exact (common139 hn he hu (le_max_left _ _)).trans hk
  obtain ⟨hne,hc,hb⟩ := large139 (C:=Fin q) hr hn (by simpa)
  exact ⟨hne,hc,fun η he hu k hk s A => (hb k s A).trans (time_large139 hn he hu hk)⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.common139
#print axioms PaperB.Overlap107.time_large139
#print axioms PaperB.Overlap107.palette139
