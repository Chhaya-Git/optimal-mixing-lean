module
public import SiteB50

@[expose] public section

/-! Control of one-site tests by their radius and by the sum of
conditional variances away from the mark. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Frame45 Independent44 Rare44 Redraw48
open AtomBudget50 Long50 Incoming50 ObserveU50
open SparseS50 SelectS50 PredictS50 Roots50 Usage50
open Draw44 (expect)
namespace ReachB50
set_option maxHeartbeats 2000000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {x y : V} {ℓ K R P T W : ℝ}

open SiteB50 LocalS50 Locality45

lemma close1 {v : V} {s t : LState G L} (h : 0 < (Fibre44.redraw (lab1 G L x v)).P s t) :
    close v s t := by
  intro z hz
  have hi : Indep G (if v = x then ∅ else {v}) := by
    split_ifs
    · exact fun _ h => (notMem_empty _ h).elim
    exact Telescope49.single G v
  refine (Root44.support L 0 hi h).1 z ?_
  intro e
  have h' : z = v := by split_ifs at e <;> simp_all only [notMem_empty,mem_singleton]
  exact hz (mono (by decide : 0 ≤ 1) ((reach_zero _ _ _).mpr h'.symm))

lemma actual_move (H : Frame G L ℓ K) (R : ℝ) (x : V) (i : C)
    {v : V} {s t : LState G L} (h : close v s t) :
    actual R ℓ x t i ≤ actual R ℓ x s i + (1+exp ℓ)^2 := by
  refine LocalS50.change H (obs R ℓ x i) (fun y => Copy50.indicator (fun u => SiteB50.good R ℓ x u y ∧ u.1.val y = i)) ?_ h
  intro y s t ht
  have hr := (reach_zero G y y).mpr rfl
  simp only [obs,SiteB50.good,Long50.small,Radius50.act_same (r:=0) ht hr,
    ht y (mono (by decide) hr)]

lemma pred_move (H : Frame G L ℓ K) (R : ℝ) (x : V) (i : C)
    {v : V} {s t : LState G L} (h : close v s t) :
    predicted R ℓ x s i ≤ predicted R ℓ x t i + (1+exp ℓ)^2 := by
  have hu (y : V) : Copy50.unitTest (proj R ℓ x i y : LState G L → _) :=
    fun u => ⟨(p_bound R ℓ x u i y).1,(p_bound R ℓ x u i y).2.trans ((Branch50.draw u y).le i)⟩
  refine LocalS50.change H _ hu ?_ (LocalS50.sym h)
  intro y s t ht
  have hr := (reach_zero G y y).mpr rfl
  simp only [proj,SiteB50.good,Long50.small,Branch50.draw,Draw44.unif_p,Atom50.eff0,
    Radius50.act_same (r:=0) ht hr]

lemma cost (x : V) (F : LState G L → ℝ) :
    (∑ v, condVar (Fibre44.redraw (lab1 G L x v)) F) = CostU50.cost x F := by
  rw [← add_sum_erase _ _ (mem_univ x),lab1,ite_eq_left rfl]
  have he : condVar (experiment L ∅ 0) F = 0 := by
    rw [Product48.var_eq,Projection48.loss,Product48.empty,sub_self]
  change condVar (experiment L ∅ 0) F + _ = _
  rw [he,zero_add]
  refine sum_congr rfl fun v hv => ?_
  rw [lab1,ite_eq_right (mem_erase.mp hv).1]
  rfl

end ReachB50
#print axioms ReachB50.pred_move
#print axioms ReachB50.cost
