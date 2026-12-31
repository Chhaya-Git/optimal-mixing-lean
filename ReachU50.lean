module
public import Roots50

@[expose] public section

/-! A one-site test followed by a neighbour test gives a
prediction with radius at most two. Only roots within distance
three can be affected by another such experiment. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Frame45 Independent44 Rare44
open Locality45 Forecast50 Roots50
namespace ReachU50
set_option maxHeartbeats 1900000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {x : V} {ℓ K R : ℝ}

lemma sub (G : Network V) (L : V → Finset C) (x : V) (f : V → ℝ)
    (hf : ∀ y, 0 ≤ f y) : (∑ v : Root G L x, f v.1) ≤ ∑ v, f v := by
  rw [← sum_image (show Set.InjOn (fun v : Root G L x => v.1) ↑(univ : Finset (Root G L x))
    from Subtype.val_injective.injOn)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => hf y

lemma card (G : Network V) (L : V → Finset C) (x : V) :
    (Fintype.card (Root G L x):ℝ) ≤ Fintype.card V :=
  Nat.cast_le.mpr (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)

lemma first (i : C) (v : Root G L x) :
    Radius50.nearby v.1 1 (Draw44.expect (Fibre44.redraw (centre v))
      (fun s => ind (colour i v s))) := by
  refine Radius50.local_redraw (Telescope49.single G v.1) ?_ ?_ 0
  · intro y hy
    exact (reach_zero _ _ _).mpr (mem_singleton.mp hy).symm
  intro s t h
  simp only [colour,h v.1 ((reach_zero _ _ _).mpr rfl)]

lemma identity (ℓ : ℝ) (v : Root G L x) :
    Radius50.nearby v.1 1 (Draw44.expect (Fibre44.redraw (stay v))
      (fun s => ind (modest ℓ v s))) := by
  unfold stay
  rw [show Fibre44.redraw (lab (G:=G) L ∅ 0) = experiment (G:=G) L ∅ 0 from rfl,
    Product48.empty]
  intro s t h
  simp only [modest,Radius50.act_same (r:=0) h ((reach_zero _ _ _).mpr rfl)]

lemma stable (H : Frame G L ℓ K) (R : ℝ) (x : V)
    (T : Root G L x → LState G L → V → Option C)
    (Y : Root G L x → LState G L → Prop)
    (h1 : ∀ v, Radius50.nearby v.1 1
      (Draw44.expect (Fibre44.redraw (T v)) (fun s => ind (Y v s))))
    (h2 : ∀ v r t, 0 < (Fibre44.redraw (T v)).P r t → ∀ y, y ≠ v.1 → t.1.val y = r.1.val y) :
    Stable T (N R ℓ) Y ((1+exp ℓ)^3) := by
  intro v s r t hq hp
  have ho := (Root44.support L (cutoff R ℓ) v.2.2.2.2.1 hq).1
  have hi := h2 v r t hp
  have h3 : (∑ j : Root G L x, ind (reach G 3 v.1 j.1)) ≤ (1+exp ℓ)^3 :=
    (sub G L x _ (fun _ => ind_nonneg _)).trans ((mass_eq_card (reach G 3 v.1)).trans_le
      (Volume45.ball_card _ H.deg _ 3))
  refine le_trans ?_ (add_le_add le_rfl h3)
  rw [prediction,prediction,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases he : reach G 3 v.1 j.1
  · rw [ind_pos he]
    have h : Copy50.unitTest (pair (T j) (N R ℓ j) (Y j)) :=
      Copy50.unit _ (Copy50.unit _ (Copy50.indicator _))
    exact (h s).2.trans (le_add_of_nonneg_left (h t).1)
  rw [ind_neg he,add_zero]
  have hn : Radius50.nearby j.1 2 (pair (T j) (N R ℓ j) (Y j)) :=
    Radius50.local_redraw j.2.2.2.2.1
      (fun _ hy => step ((reach_zero _ _ _).mpr rfl) ((G.sym _ _).mp hy))
      (h1 j) (cutoff R ℓ)
  refine le_of_eq (hn _ _ (fun y hy => ?_))
  have h : ¬reach G 1 v.1 y := fun h' => he (Bridge48.join h' (Bridge48.reverse hy))
  have h' : y ≠ v.1 := fun e => h (mono (by decide : 0 ≤ 1) ((reach_zero _ _ _).mpr e.symm))
  exact (ho y (fun e => h (step ((reach_zero _ _ _).mpr rfl) ((G.sym _ _).mp e)))).symm.trans
    (hi y h').symm

lemma colours (H : Frame G L ℓ K) (R : ℝ) (x : V) (i : C) :
    Stable centre (N R ℓ) (colour i : Root G L x → _) ((1+exp ℓ)^3) :=
  stable H R x _ _ (first i) (fun v _ _ hp y hy =>
    (Root44.support L 0 (Telescope49.single G v.1) hp).1 y (by simpa using hy))

lemma counts (H : Frame G L ℓ K) (R : ℝ) (x : V) :
    Stable stay (N R ℓ) (modest ℓ : Root G L x → _) ((1+exp ℓ)^3) :=
  stable H R x _ _ (identity ℓ) (fun _ _ _ hp y _ =>
    (Root44.support L 0 (show Indep G ∅ from fun _ h => (notMem_empty _ h).elim) hp).1
      y (notMem_empty _))

end ReachU50
#print axioms ReachU50.colours
#print axioms ReachU50.counts
