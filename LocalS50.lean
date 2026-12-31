module
public import ContractS50

@[expose] public section

/-! Changing colours near one vertex affects at most (1+d)^2
radius-one observations. This estimate holds in either direction. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Frame45 Independent44 Rare44 Redraw48
open AtomBudget50 Long50 Incoming50 ObserveU50
open Draw44 (expect)
namespace LocalS50
set_option maxHeartbeats 2000000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {x y : V} {ℓ K R P : ℝ}

open Locality45 RowS50 SparseS50

def close (y : V) (s t : LState G L) :=
  ∀ z, ¬reach G 1 y z → t.1.val z = s.1.val z

omit [Fintype V] [Fintype C] in
lemma sym {s t : LState G L} (h : close y s t) : close y t s :=
  fun z hz => (h z hz).symm

lemma support {s t : LState G L} (h : 0 < (Q G L x y).P s t) : close y s t := by
  intro z hz
  exact (Root44.support L 0 (Shape45.S_indep G y y x) h).1 z
    (fun he => hz (step ((reach_zero _ _ _).mpr rfl)
      ((G.sym _ _).mp (Shape45.S_sub G y y x he))))

lemma change (H : Frame G L ℓ K) (Z : V → LState G L → ℝ)
    (hu : ∀ v, Copy50.unitTest (Z v)) (hz : ∀ v, Radius50.nearby v 1 (Z v))
    {s t : LState G L} (h : close y s t) :
    (∑ v, Z v t) ≤ (∑ v, Z v s) + (1+exp ℓ)^2 := by
  refine le_trans ?_ (add_le_add le_rfl ((mass_eq_card (reach G 2 y)).trans_le
    (Volume45.ball_card _ H.deg _ 2)))
  rw [mass,← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  by_cases he : reach G 2 y v
  · rw [ind_pos he]
    exact (hu v t).2.trans (le_add_of_nonneg_left (hu v s).1)
  rw [ind_neg he,add_zero]
  exact le_of_eq (hz v _ _ fun z hz => h z (fun e => he (Bridge48.join e (Bridge48.reverse hz))))

lemma coarse (H : Frame G L ℓ K) (P : ℝ) {s t : LState G L} (h : close y s t) :
    mass (small P ℓ s) ≤ mass (small P ℓ t) + (1+exp ℓ)^2 := by
  refine change H (fun v u => ind (small P ℓ u v)) (fun v => Copy50.indicator _) ?_ (sym h)
  intro v s t ht
  simp only [Long50.small,Radius50.act_same (r:=0) ht ((reach_zero _ _ _).mpr rfl)]

lemma fine (H : Frame G L ℓ K) (R : ℝ) {s t : LState G L} (h : close y s t) (i : C) :
    mass (shortUser R ℓ t i) ≤ mass (shortUser R ℓ s i) + (1+exp ℓ)^2 := by
  refine change H (fun v u => ind (shortUser R ℓ u i v)) (fun v => Copy50.indicator _) ?_ h
  intro v s t ht
  have hr := (reach_zero G v v).mpr rfl
  simp only [shortUser,Long50.small,Radius50.act_same (r:=0) ht hr,ht v (mono (by decide) hr)]

end LocalS50
#print axioms LocalS50.change
#print axioms LocalS50.fine
