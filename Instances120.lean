module
public import Model120
public import Quadratic117

@[expose] public section

/-! The one- and two-colouring experiments satisfy the assumptions
needed for a common local bound, including the uniform return bound. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000
variable {q d : ℕ} {ℓ r : ℝ}

theorem Scale.one_model120 (H : Scale d q ℓ r) :
    Model120 oneN117 (jump116 (theta116 d (q-1))) ((q:ℝ)-1)
      (mOne117 q) (oneμ118 d q) := by
  obtain ⟨hq,hd,hd',hm,_⟩ := H.params117
  have hdq : q ≤ d := by exact_mod_cast (show (q:ℝ) ≤ d by linarith only [H.dp,H.qp])
  have hD : 0 < (q:ℝ)-1 := by linarith only [H.many]
  have E := one_exp118 hq hd
  refine ⟨one_sym117,fun i h => (one_mem117 i i).mp h rfl,
    one_degree117 hq,hd',hD,hm,?_,E.law,?_,?_,?_,H.witness_one117,one_upper119 hq hdq⟩
  · rw [Fintype.card_fin]
    rfl
  · exact fun a z h i => (one_mem117 a _).mpr ((E.legal a z h).1 i)
  · intro u hu
    exact score_zero117 (q:ℝ) (mOne117 q) (one_marginal117 hq hd) hu
  · intro u
    exact score_second117 (M:=mOne117 q) H.qp hD rfl (one_second117 hq hd u)

theorem Scale.two_model120 (H : Scale d q ℓ r) :
    Model120 twoN117 (pairJump117 (theta116 d (q-1))) (((q:ℝ)-1)^2)
      (mTwo117 q) (twoμ118 d q) := by
  obtain ⟨hq,hd,hd',_,hm⟩ := H.params117
  have hdq : q ≤ d := by exact_mod_cast (show (q:ℝ) ≤ d by linarith only [H.dp,H.qp])
  have hD : 0 < (q:ℝ)-1 := by linarith only [H.many]
  have E := two_exp118 hq hd
  refine ⟨two_sym117,fun i h => ((two_mem117 i i).mp h).1 rfl,
    two_degree117 hq,hd',pow_pos hD _,hm,?_,E.law,?_,?_,?_,
    H.witness_two117,two_upper119 hq hdq⟩
  · simp [Cell,mTwo117,sq]
  · exact fun a z h i => (two_mem117 a _).mpr ((E.legal a z h).1 i)
  · intro u hu
    exact score_zero117 ((q:ℝ)^2) (mTwo117 q) (pair_one117 hq hd) hu
  · intro u
    exact score_second117 (M:=mTwo117 q) (pow_pos H.qp 2) (pow_pos hD 2) rfl
      (pair_second117 hq hd u)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.one_model120
#print axioms PaperB.Overlap107.Scale.two_model120
