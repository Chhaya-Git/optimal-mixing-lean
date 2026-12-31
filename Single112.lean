module
public import SingleBridge112
public import DropScale112
public import SmallMain111

@[expose] public section

/-! A singleton miss at length d is the gain from dropping the
corresponding requirement. One further draw only increases coverage.
No lower bound on any coverage probability is required. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1300000
variable {q d D : ℕ} {p : Fin q → ℝ} {I : Finset (Fin q)} {K ℓ r : ℝ}

theorem singleton_bound112 (hp : Law p) (hk : 1 ≤ K)
    (hd : Drop112 d (axis112 p) I ∅ K) (i : Fin q) (hi : i ∈ I) :
    |singletonRatio111 d I p i| ≤ K-1 := by
  have hs : 0 ≤ singletonLine111 d I p i := by
    refine sum_nonneg fun w _ => ?_
    unfold wordWeight
    split
    · exact prod_nonneg fun k _ => hp.nn _
    exact le_rfl
  have hu := axis_drop112 hp hd Subset.rfl i
  have he := axis_miss112 hp d hi
  have h : singletonLine111 d I p i ≤ (K-1)*chance (d:=d+1) (needs111 I) p := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (axis_steps112 hp I (Nat.le_succ d)) (sub_nonneg.mpr hk))
    linarith only [hu,he]
  unfold singletonRatio111
  rcases (axis_nn112 hp (d+1) I).eq_or_lt with h₀|h₀
  · rw [←h₀,div_zero,abs_zero]
    exact sub_nonneg.mpr hk
  rw [abs_of_nonneg (div_nonneg hs h₀.le)]
  exact (div_le_iff₀ h₀).mpr h

theorem Scale.drop_axis112 (H : Scale D q ℓ r) (hp : Law p)
    (hd : d ≤ D) (hd' : D ≤ d+4) (hg : ∀ i ∈ I, |((q:ℝ)-1)*p i-1| ≤ tol q) :
    Drop112 d (axis112 p) I ∅ (K112 q ℓ) :=
  H.drop112 (axis_law112 hp) hd hd' (by rw [axis_row112 hp]; exact hg) (by simp)

theorem Scale.singleton_sharp112 (H : Scale (d+1) q ℓ r) (hp : Law p)
    (hg : ∀ i ∈ I, |((q:ℝ)-1)*p i-1| ≤ tol q) (i : Fin q) (hi : i ∈ I) :
    |singletonRatio111 d I p i| ≤ 128*ℓ/(q:ℝ) := by
  have hd := H.drop_axis112 hp (Nat.le_succ d) (by omega) hg
  exact (singleton_bound112 hp H.k_ge112 hd i hi).trans_eq
    (by rw [K112,add_sub_cancel_left])

theorem Scale.singleton_small112 (H : Scale (d+1) q ℓ r) (hp : Law p)
    (hg : ∀ i ∈ I, |((q:ℝ)-1)*p i-1| ≤ tol q) (i : Fin q) (hi : i ∈ I) :
    |singletonRatio111 d I p i| ≤ lineFactor111 q ℓ := by
  refine (H.singleton_sharp112 hp hg i hi).trans (div_le_div_of_nonneg_right ?_ H.qp.le)
  linarith only [H.lp,le_self_pow₀ H.lp (by decide : (2:ℕ) ≠ 0)]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.singleton_bound112
#print axioms PaperB.Overlap107.Scale.drop_axis112
#print axioms PaperB.Overlap107.Scale.singleton_sharp112
#print axioms PaperB.Overlap107.Scale.singleton_small112
