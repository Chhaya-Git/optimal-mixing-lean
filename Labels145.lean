module
public import Defs144
public import Coarse89
public import TailO50

@[expose] public section

/-! A coverage bound for arbitrary labels on a finite sampling space.
Unlabelled elements can be given one fixed label, which only increases coverage. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset Filter Penalty87
set_option maxHeartbeats 1700000
variable {U : Type} [Fintype U] [Nonempty U] {d k : ℕ}

omit [Nonempty U] in
theorem uniform_average145 (f : (Fin d → U) → ℝ) :
    (∑ x, f x) / Fintype.card (Fin d → U) =
      DrawO50.E (fun _ : U => (1:ℝ)/Fintype.card U) f := by
  simp only [DrawO50.E,DrawO50.weight,prod_const,card_univ,Fintype.card_fin,
    Fintype.card_fun,Nat.cast_pow,one_div,inv_pow,sum_div,inv_mul_eq_div]
  congr 2
  exact Subsingleton.elim _ _

theorem label_laplace145 (hk : 0 < k) (mark : U → Option (Fin k)) {s : ℝ}
    (hs : 0 ≤ s) :
    ((univ.filter (fun x : Fin d → U => ∀ i : Fin k, ∃ j, mark (x j) = some i)).card:ℝ) /
        Fintype.card (Fin d → U) ≤
      exp (-(1-exp (-s))*MeanO50.mean d k) := by
  let g := fun u : U => (mark u).getD ⟨0,hk⟩
  let p := fun _ : U => (1:ℝ) / Fintype.card U
  let F := fun r : Fin d → Fin k => exp (-s*(MeanO50.vacant r).card)
  have hp : DrawO50.Law (coarseLaw p g) := by
    constructor
    · intro i
      unfold coarseLaw p
      apply sum_nonneg
      intro u _
      split <;> positivity
    unfold coarseLaw
    rw [sum_comm]
    simp [p]
  have hu := TailO50.laplace (I:=Fin d) hp (by simpa) hs
  rw [Fintype.card_fin,Fintype.card_fin,←project_iid p g F] at hu
  unfold p at hu
  rw [←uniform_average145] at hu
  refine le_trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) hu
  rw [←sum_boole]
  refine sum_le_sum fun x _ => ?_
  split
  next h =>
    have he : MeanO50.vacant (g ∘ x) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨j,hj⟩ := h i
      exact (mem_filter.mp hi).2 j (mem_univ j) (by simp [g,hj])
    simp [F,he]
  exact (exp_pos _).le

theorem labels145 (hk : 0 < k) (mark : U → Option (Fin k)) :
    ((univ.filter (fun x : Fin d → U => ∀ i : Fin k, ∃ j, mark (x j) = some i)).card:ℝ) /
      Fintype.card (Fin d → U) ≤ Real.exp (-(k:ℝ)*(1-1/(k:ℝ))^d) := by
  have ht := (((tendsto_const_nhds (x:=(1:ℝ))).sub
    tendsto_exp_neg_atTop_nhds_zero).neg.mul_const (MeanO50.mean d k)).rexp
  rw [sub_zero,neg_one_mul,MeanO50.mean,←neg_mul] at ht
  refine ge_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
  exact label_laplace145 hk mark hs

end PaperB.Overlap107
#print axioms PaperB.Overlap107.uniform_average145
#print axioms PaperB.Overlap107.label_laplace145
#print axioms PaperB.Overlap107.labels145
