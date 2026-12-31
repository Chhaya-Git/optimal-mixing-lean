module
public import JSCoreMain

@[expose] public section

/-! Isolate the exact fixed-profile input to the marked matching argument. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107.JSCore
open Real Finset SlotsBF50 GraphBM50 Filter
set_option maxHeartbeats 840000

variable {q n m d : ℕ} {c : ℝ}

/-- Nᵢⱼ counts edges between the two colours, regardless of orientation. -/
def pool (w : Slots m → Fin q) (i j : Fin q) := hits i j w + hits j i w

def largePools (d : ℕ) (f : Fin n → Fin q) (w : Slots m → Fin q) : Prop :=
  ∀ i j, i ≠ j →
    (1-fraction d q)*d*(HistBE50.freq f i:ℝ)/q ≤ pool w i j

theorem full_pools (hd : 0 < d) (hz : coreZone150 d q) (hn : 0 < n)
    (h : n*d = 2*m) {f : Fin n → Fin q} {w : Slots m → Fin q}
    (hw : full (fraction d q) (classes f) w) : largePools d f w := by
  intro i j hij
  have ht := hw j i hij.symm
  rw [max_comm] at ht
  have hs := add_le_add (hw i j hij) ht
  rw [←two_mul, ←mul_assoc,←show (n:ℝ)*d = 2*m by exact_mod_cast h] at hs
  refine le_trans ?_ hs
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have eq : (1-fraction d q)*d*(HistBE50.freq f i:ℝ)/q =
      (n:ℝ)*d*cap (fraction d q) (classes f i) q := by
    unfold cap classes ModeBE50.empirical
    rw [Fintype.card_fin]
    field_simp
  rw [eq]
  have ha := sub_nonneg.mpr (frac hd hz).2
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (Nat.cast_nonneg _)) (by positivity)

lemma by_word {I : Type} [Fintype I] (g : Deals (Fin n) d m → I)
    (P : Deals (Fin n) d m → Prop) :
    prob P = ∑ w, prob (fun e => P e ∧ g e = w) := by
  simp_rw [prob_cast145]
  rw [←sum_div, ← Nat.cast_sum]
  have hm : Set.MapsTo g ↑(univ.filter P) ↑(univ : Finset I) :=
    fun _ _ => mem_univ _
  refine congrArg (fun k : ℕ => (k:ℝ) / (Fintype.card (Deals (Fin n) d m):ℝ)) ?_
  rw [card_eq_sum_card_fiberwise hm]
  apply sum_congr rfl
  intro i _
  congr 1
  ext e
  simp

/-- It suffices to bound the fraction of simple deals with empty core conditional on a
fixed allowed endpoint-colour word. No probability model for impossible words is needed. -/
def conditional (c : ℝ) (d q : ℕ) : Prop :=
  ∀ᶠ n in evenSizes115 d, ∀ m, n*d = 2*m →
    ∀ f : Fin n → Fin q, balanced (fraction d q) (classes f) →
    ∀ w : Slots m → Fin q, SlotsBF50.allowed (· ≠ ·) w → largePools d f w →
      HistBE50.freq w = (fun i => HistBE50.freq f i * d) →
      prob (fun e : Deals (Fin n) d m => simpleBad f e ∧ f ∘ source e = w) ≤
      prob (fun e : Deals (Fin n) d m => f ∘ source e = w) * exp (-(n:ℝ)*(c*penalty150 d q))

theorem residual_of_conditional (hd : 0 < d) (hz : coreZone150 d q)
    (H : conditional c d q) : residual c d q := by
  filter_upwards [H,(eventually_gt_atTop 0).filter_mono (evenSizes115.le d)] with n h hn
  intro m hm f hb
  let g := fun e : Deals (Fin n) d m => f ∘ source e
  rw [by_word g, by_word g (succeeds (· ≠ ·) f), sum_mul]
  refine sum_le_sum fun w _ => ?_
  by_cases hw : ∃ e : Deals (Fin n) d m,
    (simpleBad f e ∧ routine (fraction d q) f e) ∧ g e = w
  · obtain ⟨e,⟨he,hh⟩,rfl⟩ := hw
    have ht : SlotsBF50.allowed (· ≠ ·) (g e) := fun k =>
      he.2.1 _ _ ((EdgeBL50.adjacent he.1).mpr ⟨(k,false),rfl,rfl⟩)
    have hc := h m hm f hb (g e) ht (full_pools hd hz hn hm hh.2) (SlotsBF50.law e f)
    refine (deals_mono145 ?_).trans (hc.trans (mul_le_mul_of_nonneg_right
      (deals_mono145 ?_) (exp_pos _).le))
    · exact fun _ h => ⟨h.1.1,h.2⟩
    · intro e' h
      exact ⟨show SlotsBF50.allowed (· ≠ ·) (g e') from (show g e' = g e from h).symm ▸ ht,h⟩
  push Not at hw
  have hx : ∀ e, ¬((simpleBad f e ∧ routine (fraction d q) f e) ∧ g e = w) :=
    fun e h => hw e h.1 h.2
  rw [prob_cast145,filter_false_of_mem (fun e _ => hx e),card_empty,Nat.cast_zero,zero_div]
  unfold prob
  positivity

theorem saving_of_conditional (hd : 0 < d) (hz : coreZone150 d q) (hc : c ≤ 1/64)
    (H : conditional c d q) : saving150 c d q :=
  saving_of_residual hd hz hc (residual_of_conditional hd hz H)

end PaperB.Overlap107.JSCore
#print axioms PaperB.Overlap107.JSCore.full_pools
#print axioms PaperB.Overlap107.JSCore.saving_of_conditional
