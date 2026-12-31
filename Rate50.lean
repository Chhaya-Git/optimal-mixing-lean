module
public import Corners50
public import Scalar50

@[expose] public section

/-! A recolouring changes the number of available colours at another
site by at most one. Hence the difference of the two per-colour
rates is at most their product. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Moves49 Rates49 Forms50 Moment50
namespace Rate50
set_option maxHeartbeats 1400000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
    {x y : V} {s t r q : LState G L}

lemma pos (u : ℝ) (x : V) (s : LState G L) : 0 < rate u x s :=
  one_div_pos.mpr ((size s x).trans_le (le_max_right _ _))

lemma small (u : ℝ) (x : V) (s : LState G L) : rate u x s ≤ 1 :=
  one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    ((show (1:ℝ) ≤ (act L s x).card by exact_mod_cast card_pos.mpr ⟨_,mem_act_self L s x⟩).trans (le_max_right _ _)) |>.trans_eq (by norm_num)

lemma upper {u : ℝ} (hu : 0 < u) (x : V) (s : LState G L) : rate u x s ≤ 1/u :=
  one_div_le_one_div_of_le hu (le_max_left _ _)

lemma sub (x : V) (h : atSite y s r) : act L s x ⊆ insert (r.1.val y) (act L r x) := by
  intro c hc
  by_cases h' : c = r.1.val y
  · exact mem_insert.mpr (.inl h')
  obtain ⟨ha,hb⟩ := mem_filter.mp hc
  refine mem_insert.mpr (.inr (mem_filter.mpr ⟨ha,fun v hv => ?_⟩))
  by_cases e : v = y
  · subst v; exact h'
  rw [h _ e]; exact hb v hv

lemma price (u : ℝ) (x : V) (h : atSite y s r) :
    max u ((act L s x).card:ℝ) ≤ max u ((act L r x).card:ℝ) + 1 := by
  have hc : ((act L s x).card:ℝ) ≤ (act L r x).card + (1:ℝ) :=
    by exact_mod_cast (card_le_card (sub x h)).trans (card_insert_le _ _)
  exact max_le ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
    (hc.trans (add_le_add_left (le_max_right _ _) _))

lemma single (u : ℝ) (x : V) (h : atSite y s r) :
    rate u x r - rate u x s ≤ rate u x r * rate u x s := by
  have hs := (size s x).trans_le (le_max_right u _)
  have hr := (size r x).trans_le (le_max_right u _)
  unfold rate
  field_simp
  linarith only [price u x h]

lemma change (u : ℝ) (x : V) (h : atSite y s r) :
    |rate u x r - rate u x s| ≤ rate u x r * rate u x s := by
  apply abs_le.mpr
  exact ⟨by linarith only [single u x (at_symm h)],single u x h⟩

lemma twice (u : ℝ) (x : V) (h : atSite y s r) :
    rate u x r ≤ 2 * rate u x s := by
  have e := mul_le_of_le_one_left (nn u x s) (small u x r)
  linarith only [single u x h,e]

end Rate50
#print axioms Rate50.change
#print axioms Rate50.twice
