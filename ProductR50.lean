module
public import ChargeR50

@[expose] public section

/-! Every missed colour among the frozen neighbours contributes
the exponential of its exterior charge to the ambient score. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 PlanE50
open EdgesT50 ExposeT50 MissT50 HolesT50
namespace ProductR50
set_option maxHeartbeats 1500000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
  {T W : Finset V} {m M q : ℕ} {u p r z d H A R : ℝ} {v y : V} {s t : Sample V}

open OuterR50
variable {P : Plan (graph s) C}

lemma factor (hm : 2 ≤ m) (P : Plan (graph s) C) (v : V) (i : C) :
    exp (-alpha P (frozen P m) v i) *
      ind (miss (holes P.state.val (frozen P m) (v,i)) s) ≤
    ∏ y ∈ (graph s).nb v, P.factor m i y := by
  by_cases h : miss (holes P.state.val (frozen P m) (v,i)) s
  · rw [ind_pos h,mul_one]
    let T := frozen P m
    have he : ∏ y ∈ (graph s).nb v ∩ T, P.factor m i y = 1 := by
      refine prod_eq_one fun y hy => ?_
      obtain ⟨hy,ht⟩ := mem_inter.mp hy
      rw [Plan.factor,ite_eq_left (show P.frozen m y from (mem_filter.mp ht).2),
        ind_pos ((miss_iff.mp h) y hy ht)]
    have hg : (graph s).nb v \ ((graph s).nb v ∩ T) = (graph s).nb v \ T := by
      ext y
      simp only [mem_sdiff,mem_inter]
      tauto
    rw [← prod_sdiff (show (graph s).nb v ∩ T ⊆ (graph s).nb v from inter_subset_left),hg,he,mul_one,alpha,← sum_neg_distrib,Real.exp_sum]
    exact prod_le_prod₀ (fun _ _ => (exp_pos _).le)
      (fun _ hy => OuterR50.factor hm (mem_sdiff.mp hy).2 i)
  rw [ind_neg h,mul_zero]
  exact prod_nonneg fun y _ => (P.probability m i y).1

lemma score (hm : 2 ≤ m) (P : Plan (graph s) C) (v : V) :
    (∑ i, exp (-alpha P (frozen P m) v i) *
      ind (miss (holes P.state.val (frozen P m) (v,i)) s)) ≤ P.score m v :=
  sum_le_sum fun i _ => factor hm P v i

end ProductR50
#print axioms ProductR50.score
