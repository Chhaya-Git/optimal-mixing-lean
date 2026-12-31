module
public import JSGroupSum
public import JSExpose

@[expose] public section

/-! Integrate over the stub labellings at a fixed endpoint word. The
remaining bound concerns a uniform labelling and an independent uniform rank. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107.Peel
open Finset SlotsBF50 Real Filter
set_option maxHeartbeats 1250000

variable {q n m d : ℕ} {f : Fin n → Fin q} {w : Slots m → Fin q}

def badRanks {V : Type} [Fintype V] (f : V → Fin q) (C : Stub V d → Label (Fin q))
    (k : ℕ) : ℕ := (univ.filter (broken f C k)).card

def rankCount (V : Type) [Fintype V] (d : ℕ) : ℕ := Fintype.card (Rank (Stub V d))

lemma ranks_pos (V : Type) [Fintype V] (d : ℕ) : 0 < rankCount V d :=
  Fintype.card_pos_iff.mpr ⟨Fintype.equivFin _⟩

def riskBound (d : ℕ) (f : Fin n → Fin q) (w : Slots m → Fin q) (k : ℕ) (ε : ℝ) :=
  (↑(∑ C ∈ assignments d f w, badRanks f C k) : ℝ) ≤
    ((assignments d f w).card:ℝ) * rankCount (Fin n) d * ε

theorem deal_bound {ε : ℝ} {k : ℕ} (hx : Nonempty (Stub (Fin n) d))
    (hw : SlotsBF50.allowed (· ≠ ·) w) (hr : riskBound d f w k ε) :
    prob (fun e : Deals (Fin n) d m => JSCore.simpleBad f e ∧ f ∘ source e = w) ≤
    prob (fun e : Deals (Fin n) d m => f ∘ source e = w) * ε := by
  have hu : ((wordFibre d f w).filter (failure f)).card ≤ ((wordFibre d f w).card:ℝ) * ε := by
    refine grouped_risk assignment_fair (ranks_pos _ _) ?_ hr
    intro C hc
    exact rank_bound (mem_filter.mp hc).2.1 (assignment_distinct hc hw) hx (assignment_cell hc) k
  have hs : (univ.filter (fun e : Deals (Fin n) d m => JSCore.simpleBad f e ∧ f ∘ source e = w)) ⊆
      (wordFibre d f w).filter (failure f) := by
    intro e he
    obtain ⟨h₀,h₁,h₂⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h₂⟩,h₁.1,h₁.2.2⟩
  rw [prob_cast145,prob_cast145,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact (Nat.cast_le.mpr (card_le_card hs)).trans hu

def averageRisk (c : ℝ) (d q : ℕ) : Prop :=
  ∀ᶠ n in evenSizes115 d, ∀ m, n*d = 2*m →
    ∀ f : Fin n → Fin q, JSCore.balanced (JSCore.fraction d q) (JSCore.classes f) →
    ∀ w : Slots m → Fin q, SlotsBF50.allowed (· ≠ ·) w → JSCore.largePools d f w →
      HistBE50.freq w = (fun i => HistBE50.freq f i * d) →
      ∃ k : ℕ, riskBound d f w k (exp (-(n:ℝ)*(c*penalty150 d q)))

theorem conditional_of_risk {c : ℝ} (hd : 0 < d) (H : averageRisk c d q) :
    JSCore.conditional c d q := by
  filter_upwards [H,(eventually_gt_atTop 0).filter_mono (evenSizes115.le d)] with n h hn
  intro m hm f hb w hw hp hf
  obtain ⟨k,hk⟩ := h m hm f hb w hw hp hf
  exact deal_bound ⟨(⟨0,hn⟩,⟨0,hd⟩)⟩ hw hk

theorem saving_of_risk {c : ℝ} (hd : 0 < d) (hz : coreZone150 d q) (hc : c ≤ 1/64)
    (H : averageRisk c d q) : saving150 c d q :=
  JSCore.saving_of_conditional hd hz hc (conditional_of_risk hd H)

end PaperB.Overlap107.Peel
#print axioms PaperB.Overlap107.Peel.deal_bound
#print axioms PaperB.Overlap107.Peel.saving_of_risk
