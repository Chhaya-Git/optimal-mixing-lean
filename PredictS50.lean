module
public import SparseS50

@[expose] public section

/-! A predicted short-user count for any fixed colour. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Frame45 Independent44 Rare44 Redraw48
open AtomBudget50 Long50 Incoming50 ObserveU50
open Draw44 (expect)
namespace PredictS50
set_option maxHeartbeats 2000000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {x y : V} {ℓ K R P : ℝ}

open RowS50 SparseS50

def users (s : LState G L) (i : C) (y : V) := (G.nb y).Nonempty ∧ s.1.val y = i

omit [Fintype C] in
lemma class_bound (h : Column50.Induced G A) (hi : Classes A ℓ) (s : LState G L) (i : C) :
    mass (users s i) ≤ bound V ℓ := by
  rw [mass_eq_card]
  refine hi _ ?_
  intro y hy v hv hv'
  obtain ⟨hy,he⟩ := (mem_filter.mp hy).2
  obtain ⟨hy',he'⟩ := (mem_filter.mp hv').2
  exact s.1.2 _ _ (h.2 y hy v hv hy') (he.trans he'.symm)

lemma nonempty (H : Frame G L ℓ K) (hr : 1 ≤ R) (s : LState G L)
    (hy : small R ℓ s y) : (G.nb y).Nonempty := by
  have hp := H.pos
  have hl : 1 ≤ ℓ := by linarith [H.min]
  by_contra hn
  have he : act L s y = L y := filter_true_of_mem fun _ _ z hz => (hn ⟨z,hz⟩).elim
  rw [Long50.small,div_lt_div_iff₀ hp (Rates49.size s y),he] at hy
  have hb : ((univ \ L y).card:ℝ) + ((L y).card:ℝ) = Fintype.card C :=
    by exact_mod_cast (card_sdiff_add_card_eq_card (subset_univ (L y))).trans card_univ
  have hq := (H.window 0).hrℓ
  rw [Frame45.ratio,div_le_iff₀ (Nat.cast_pos.mpr H.hq)] at hq
  have hc : (Fintype.card C:ℝ) < 3*ℓ^2 := by
    linarith only [hy,H.bans y,hb,le_self_pow₀ hl (by decide : 2 ≠ 0),
      mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α:=ℝ) (L y).card)]
  linarith only [hq,mul_lt_mul_of_pos_left hc hp,MarginU50.power H.min
    (by decide : 3 ≤ 100),show 0 ≤ ℓ^3 by positivity]

lemma point (H : Frame G L ℓ K) (hP : 1 ≤ P) (hpr : P ≤ R) (hr : cap P ≤ R)
    (hc : 2 * cap R ≤ ℓ) (s : LState G L) (i : C) (x y : V) :
    (Q G L x y).hit (fun t => shortUser R ℓ t i y) s ≤
      ind (bad P ℓ s y) + ind (users s i y) * (1/ℓ^8) := by
  have hp := H.pos
  by_cases hb : bad P ℓ s y
  · rw [ind_pos hb]
    exact (Copy50.unit (Q G L x y) (Copy50.indicator (fun t => shortUser R ℓ t i y)) s).2.trans
      (le_add_of_nonneg_right (mul_nonneg (ind_nonneg _) (by positivity)))
  rw [ind_neg hb,zero_add]
  by_cases hu : users s i y
  · rw [ind_pos hu,one_mul]
    exact (Marked44.hit_mono _ (fun t ht => ht.1) s).trans (row H hP hpr hr hc s x y hb)
  rw [ind_neg hu,zero_mul]
  refine le_of_eq (sum_eq_zero fun t _ => ?_)
  rcases ((Q G L x y).nonneg s t).eq_or_lt with h|h
  · rw [← h,zero_mul]
  have hh := (Root44.support L 0 (Shape45.S_indep G y y x) h).1 y
    (fun he => G.loopless y (Shape45.S_sub G y y x he))
  have ht : ¬shortUser R ℓ t i y := fun ht =>
    hu ⟨nonempty H (hP.trans hpr) t ht.1,hh.symm.trans ht.2⟩
  rw [ind_neg ht,mul_zero]

theorem all (H : Frame G L ℓ K) (hP : 1 ≤ P) (hpr : P ≤ R) (hr : cap P ≤ R)
    (hc : 2 * cap R ≤ ℓ) (h : Column50.Induced G A)
    (hb : Centred45.residual A (exp ℓ)) (hn : exp ℓ ^ 6 ≤ Fintype.card V)
    (hi : Classes A ℓ) (s : LState G L) (i : C) (x : V)
    (hm : mass (small P ℓ s) ≤ 2 * tau V ℓ) :
    (∑ y, (Q G L x y).hit (fun t => shortUser R ℓ t i y) s) ≤ beta V ℓ / 8 := by
  have hp := H.pos
  have hu := sum_le_sum (s:=univ) fun y _ => point H hP hpr hr hc s i x y
  rw [sum_add_distrib,← sum_mul] at hu
  refine hu.trans ((add_le_add (sparse H h hb hn s hm)
    (mul_le_mul_of_nonneg_right (class_bound h hi s i) (by positivity))).trans ?_)
  have he : bound V ℓ * (1/ℓ^8) ≤ beta V ℓ/16 := by
    have hn' : 0 < (Fintype.card V:ℝ) := lt_of_lt_of_le (by positivity) hn
    unfold bound beta
    field_simp
    linarith only [H.min,le_self_pow₀ (by linarith [H.min] : 1 ≤ ℓ) (by decide : 3 ≠ 0)]
  linarith only [he]

end PredictS50
#print axioms PredictS50.nonempty
#print axioms PredictS50.all
