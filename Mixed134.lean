module
public import Mass133

@[expose] public section

/-! Polarize the second moment of the linear tests, then evaluate
on the indicators of two directed edges. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1700000

variable {C : Type} [Fintype C] {N : C → Finset C} {F : C → C → ℝ}
  {d : ℕ} {M D : ℝ} {μ : marked118 C d → ℝ}

private def jointSlots134 (N : C → Finset C) (F u v : C → C → ℝ) :=
  ∑ i, ∑ j ∈ N i, ∑ k ∈ N i, u i j * v i k * F j k

private theorem polar_slots134 (hs : ∀ i j, F i j = F j i) (u v : C → C → ℝ) :
    slotForm117 N F (u + v) =
    slotForm117 N F u + slotForm117 N F v + 2*jointSlots134 N F u v := by
  have hvu : jointSlots134 N F v u = jointSlots134 N F u v := by
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [hs k j,mul_comm (v i k)]
  rw [two_mul]
  conv_rhs => rhs; rhs; rw [←hvu]
  simp only [slotForm117,jointSlots134,←sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  simp only [Pi.add_apply]
  ring

private theorem Model120.polar134 (H : Model120 N F D M μ)
    (hs : ∀ i j, F i j = F j i) (u v : C → C → ℝ) :
    (∑ p, μ p * score117 d M u p * score117 d M v p) =
    (d:ℝ)*M*(inner117 N u v + ((d:ℝ)-1)*jointSlots134 N F u v) := by
  have he : (∑ p, μ p * (score117 d M (u+v) p)^2) =
      (∑ p, μ p * (score117 d M u p)^2) + (∑ p, μ p * (score117 d M v p)^2) +
        2*(∑ p, μ p * score117 d M u p * score117 d M v p) := by
    rw [mul_sum,←sum_add_distrib,←sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    simp only [score117,Pi.add_apply,sum_add_distrib]
    ring
  have hn : normSq117 N (u+v) = normSq117 N u + normSq117 N v + 2*inner117 N u v := by
    simp only [normSq117,inner117,mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [Pi.add_apply]
    ring
  rw [H.second,H.second,H.second] at he
  unfold varForm117 at he
  rw [hn, polar_slots134 hs] at he
  linarith only [he]

private def point134 (a : C × C) (i j : C) : ℝ := if (i,j) = a then 1 else 0

omit [Fintype C] in
private theorem point_score134 (a : C × C) (p : marked118 C d) :
    score117 d M (point134 a) p =
    M * (hist115 (fun i => (p.1,p.2 i)) a : ℝ) := by
  unfold score117 hist115
  rw [←sum_boole]
  refine congrArg (M * ·) (sum_congr rfl fun i _ => ?_)
  unfold point134
  split <;> simp_all

private theorem point_test134 (a : C × C) (ha : a.2 ∈ N a.1) (g : C → C → ℝ) :
    (∑ i, ∑ j ∈ N i, point134 a i j * g i j) = g a.1 a.2 := by
  rw [sum_eq_single a.1]
  · rw [sum_eq_single a.2]
    · simp [point134]
    · intro j _ hj
      simp [point134, show (a.1,j) ≠ a from fun h => hj (congrArg Prod.snd h)]
    · exact fun h => (h ha).elim
  · intro i _ hi
    exact sum_eq_zero fun j _ => by
      simp [point134, show (i,j) ≠ a from fun h => hi (congrArg Prod.fst h)]
  · simp

private theorem point_joint134 (a b : C × C) (ha : a.2 ∈ N a.1) (hb : b.2 ∈ N b.1) :
    jointSlots134 N F (point134 a) (point134 b) =
    (if a.1 = b.1 then F a.2 b.2 else 0) := by
  unfold jointSlots134
  simp only [mul_assoc,←mul_sum]
  rw [point_test134 a ha (fun i j => ∑ k ∈ N i, point134 b i k * F j k)]
  by_cases h : a.1 = b.1
  · rw [ite_eq_left h,h,sum_eq_single b.2]
    · simp [point134]
    · intro k _ hk
      simp [point134,show (b.1,k) ≠ b from fun he => hk (congrArg Prod.snd he)]
    · exact fun hn => (hn hb).elim
  rw [ite_eq_right h]
  exact sum_eq_zero fun k _ => by
    have hk : (a.1,k) ≠ b := by
      intro he
      have hp := congrArg Prod.fst he
      exact h hp
    simp [point134,hk]

theorem Model120.mixed134 (H : Model120 N F D M μ) (hs : ∀ i j, F i j = F j i)
    (a b : C × C) (ha : a.2 ∈ N a.1) (hb : b.2 ∈ N b.1) :
    (∑ p : marked118 C d, μ p * (hist115 (fun i => (p.1,p.2 i)) a:ℝ) *
      (hist115 (fun i => (p.1,p.2 i)) b:ℝ)) =
    ((d:ℝ)/M) * ((if a = b then 1 else 0) +
      ((d:ℝ)-1)*(if a.1 = b.1 then F a.2 b.2 else 0)) := by
  have h := H.polar134 hs (point134 a) (point134 b)
  have hab : inner117 N (point134 a) (point134 b) = (if a = b then 1 else 0) := by
    rw [inner117,point_test134 a ha,point134,Prod.mk.eta]
  rw [hab,point_joint134 a b ha hb] at h
  have hm := H.mp
  apply mul_left_cancel₀ (show M^2 ≠ 0 by positivity)
  rw [mul_sum]
  refine Eq.trans ?_ (h.trans ?_)
  · refine sum_congr rfl fun p _ => ?_
    rw [point_score134,point_score134]
    ring
  · field_simp

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Model120.mixed134
