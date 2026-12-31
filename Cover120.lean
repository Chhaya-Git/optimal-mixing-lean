module
public import Shell120

@[expose] public section

/-! Every normalized deviation has a test with strictly negative cost.
Continuity and compactness make a single finite menu of tests sufficient. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000
variable {C : Type} [Fintype C]

theorem compact120 (N : C → Finset C) : IsCompact (shell120 N) := by
  have hb : IsCompact {x : C → C → ℝ | ∀ i j, |x i j| ≤ 2} := by
    have he : {x : C → C → ℝ | ∀ i j, |x i j| ≤ 2} =
        Set.Icc (fun _ _ => (-2:ℝ)) (fun _ _ => (2:ℝ)) := by
      ext x
      simp only [Set.mem_ofPred_eq,Set.mem_Icc,Pi.le_def,abs_le,forall_and]
    rw [he]
    exact isCompact_Icc
  unfold shell120
  rw [Set.ofPred_and]
  apply hb.inter_right
  simp only [Set.ofPred_and,Set.ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq ?_ ?_)
    (IsClosed.inter (isClosed_eq ?_ continuous_const) (isClosed_le continuous_const ?_))
  · fun_prop
  · fun_prop
  · unfold rowMass117
    fun_prop
  · unfold normSq117
    fun_prop

theorem cover120 {N : C → Finset C} {F : C → C → ℝ} {D d M : ℝ}
    (hcard : ∀ i, ((N i).card:ℝ) = D) (hD : 0 < D) (hd : 1 ≤ d) (hM : 0 < M)
    (hw : ∀ x : C → C → ℝ, (∀ i j, x i j = x j i) →
      (∑ i, rowMass117 N x i) = 0 → witness117 N F D d x) :
    ∃ S : Finset (C → C → ℝ), (∀ u ∈ S, allowed120 N u) ∧
      ∀ x ∈ shell120 N, ∃ u ∈ S, cost120 N F d M u x < -(M/20) := by
  let U (u : {u // allowed120 N u}) := {x | cost120 N F d M u.val x < -(M/20)}
  have ho (u) : IsOpen (U u) :=
    isOpen_lt (cost_cont120 N F d M u.val) continuous_const
  have hc : shell120 N ⊆ ⋃ u, U u := by
    rintro x ⟨hb,hs,hz,hn⟩
    have ha : allowed120 N (test117 N D d x) := by
      refine ⟨test_zero117 hcard hD hd x hz,fun i j hj => ?_⟩
      exact (test_max117 hcard hD hd (fun i j _ => hb i j) i j hj).trans (by norm_num)
    refine Set.mem_iUnion.mpr ⟨⟨test117 N D d x,ha⟩,?_⟩
    have hp : cost120 N F d M (test117 N D d x) x ≤ -(M/10)*normSq117 N x :=
      gain117 hcard hD hd hM (hw x hs hz) le_rfl le_rfl
    exact hp.trans_lt (by linarith only [hM,mul_le_mul_of_nonneg_left hn hM.le])
  obtain ⟨T,hT⟩ := (compact120 N).elim_finite_subcover U ho hc
  refine ⟨T.image Subtype.val,?_,?_⟩
  · intro u hu
    obtain ⟨v,_,rfl⟩ := mem_image.mp hu
    exact v.property
  intro x hx
  obtain ⟨u,hu,hux⟩ := Set.mem_iUnion₂.mp (hT hx)
  exact ⟨u.val,mem_image_of_mem _ hu,hux⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.compact120
#print axioms PaperB.Overlap107.cover120
