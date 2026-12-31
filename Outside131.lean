module
public import Kernel131

@[expose] public section

/-! Outside any fixed neighbourhood of the unique one-word optimizer,
the normalized count remains negligible after any fixed polynomial loss. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset Filter
set_option maxHeartbeats 1500000

theorem outside131 {d q : ℕ} (hq : 3 ≤ q) (hd : q-1 ≤ d)
    {U : Set (OneData114 d q)} (hu : IsOpen U) (hc : (oneFlat114 q,oneWord114 d) ∈ U)
    (k : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ (V J : Type) [Fintype V] [Nonempty V] [Fintype J]
      (e : J × Bool ≃ V × Fin d), n₀ ≤ Fintype.card V →
      (Fintype.card V : ℝ)^k * exp (-((Fintype.card V:ℝ)*Draw84.rate d q)) *
        (∑ f ∈ singleSet115 V d q Uᶜ, shuffle115 (ports115 f) (opp115 e Prod.swap)) < η := by
  obtain ⟨δ,hδ,hgap⟩ := one_gap114 hq hd hu hc
  have hdec := tendsto_pow_const_mul_const_pow_of_lt_one k (exp_pos _).le
    (exp_lt_one_iff.mpr (neg_neg_of_pos (half_pos hδ)))
  obtain ⟨n₀,hn⟩ := eventually_atTop.mp
    ((penalty_eventual115 q d 1 hδ).and (hdec.eventually (gt_mem_nhds hη)))
  refine ⟨n₀,?_⟩
  intro V J _ _ _ e hV
  obtain ⟨hpen,hsmall⟩ := hn (Fintype.card V) hV
  have hupp := hpen (Draw84.rate d q)
  rw [one_mul] at hupp
  have hc' := single_count115 e (by omega : 0 < d) (U:=Uᶜ) hgap
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hc'.trans hupp) (by positivity)) ?_
  rw [mul_assoc,←exp_add,show -((Fintype.card V:ℝ)*Draw84.rate d q) +
    (Fintype.card V:ℝ)*(Draw84.rate d q - δ/2) = (Fintype.card V:ℝ)*(-(δ/2)) by ring,
    exp_nat_mul]
  exact hsmall

end PaperB.Overlap107
#print axioms PaperB.Overlap107.outside131
