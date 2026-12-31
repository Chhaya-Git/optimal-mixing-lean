module
public import LogTilt120
public import EdgeCost120

@[expose] public section

/-! Cancellation of the linear term, the variance and the edge entropy on a shell. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C V J : Type} [Fintype C] [Fintype V] [Fintype J]
  {N : C → Finset C} {F u x : C → C → ℝ} {d : ℕ}
  {M D R : ℝ} {μ : marked118 C d → ℝ}
variable [Nonempty V]

theorem Model120.exponent (H : Model120 N F D M μ)
    (hu : allowed120 N u) (hR : 0 < R) (hr : 2*R ≤ radius117 d M)
    (f : V → marked118 C d) (hv : ∀ v i, (f v).2 i ∈ N (f v).1)
    (hc : close117 N M (centre115 f) (words115 f) (2*R))
    (ht : cost120 N F d M u (normal120 N (shift117 M (centre115 f) (words115 f)) R)
      < -(M/20)) :
    ((Fintype.card V:ℝ)*log (partition119 μ (Y120 d M R u)) -
       ∑ v, Y120 d M R u (f v)) +
      (Fintype.card V:ℝ) * ((d:ℝ)/2 * (log M - entropy (emp115 (ports115 f)))) ≤
        -((Fintype.card V:ℝ)*R^2*(M/20)) := by
  have he := edge_cost120 H.dp H.card H.pos H.mp H.size f hv
    (fun i j hj => (hc i j hj).le.trans hr)
  have hp := H.partition hu hR.le hr
  have ht' := mul_le_mul_of_nonneg_left ht.le
    (show 0 ≤ (Fintype.card V:ℝ)*R^2 by positivity)
  unfold Y120
  rw [←mul_sum,score_total120 H.dp f hv hu.1]
  apply le_trans _ (ht'.trans_eq (by ring))
  rw [cost120,normal_inner120,normal_norm120]
  have hn : 0 ≤ (Fintype.card V:ℝ) := by positivity
  have hl := mul_le_mul_of_nonneg_left hp hn
  have hr' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
    (show 0 ≤ (d:ℝ)/2 by positivity)) hn
  refine (add_le_add (sub_le_sub hl le_rfl) hr').trans_eq ?_
  field_simp
  ring

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Model120.exponent
