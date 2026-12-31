module
public import BalanceGraph50

@[expose] public section

/-! Translate the joint estimate back to the source colouring.
This form can be applied before any independent-set recording. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Frame45 Independent44 Rare44 Redraw48
open AtomBudget50 Long50 Incoming50 ObserveU50
open SparseS50 SelectS50 PredictS50 Roots50 Usage50
open Draw44 (expect)
namespace SourceB50
set_option maxHeartbeats 2000000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {x y : V} {ℓ K R P T W : ℝ}

open BulkB50 Moves49 Rates49
variable {i : ↥(L x)} {κ δ : ℝ}

def modest (T ℓ : ℝ) (s : LState G L) (v : V) :=
  (G.nb v).Nonempty ∧ L v = univ ∧ ShortB50.modest T ℓ s v

def Good (R ℓ T : ℝ) (s : LState G L) :=
  few R ℓ s ∧ (Fintype.card V:ℝ)/256 ≤ mass (modest T ℓ s)

def loss (u R ℓ T : ℝ) (f : LState G L → ℝ) :=
  ∑ s, ind (¬Good R ℓ T s) * ∑ v, ∑ t ∈ choices v s, rate u v s * (f t - f s)^2

omit [Fintype C] in
lemma subset (s : Env G L x i) (v : V) : act (mark G L x i) s v ⊆ act L (src s) v := by
  intro a ha
  obtain ⟨hm,he⟩ := mem_filter.mp ha
  refine mem_filter.mpr ⟨?_,he⟩
  unfold mark at hm
  split_ifs at hm
  · exact (mem_erase.mp hm).2
  exact hm

lemma source (s : Env G L x i) (hs : BulkB50.bulk R ℓ T x s) : Good R ℓ T (src s) := by
  refine ⟨fun j => le_trans ?_ (hs.1 j),hs.2.trans ?_⟩
  · refine sum_le_sum fun v _ => ?_
    by_cases h : shortUser R ℓ (src s) j v
    · have he : shortUser R ℓ s j v := ⟨h.1.trans_le
        (one_div_le_one_div_of_le (Rates49.size s v) (Nat.cast_le.mpr
          (card_le_card (subset s v)))),h.2⟩
      rw [ind_pos h,ind_pos he]
    rw [ind_neg h]
    exact ind_nonneg _
  refine sum_le_sum fun v _ => ?_
  by_cases h : light T ℓ x s v
  · have hy : v ∉ G.nb x := fun e => h.1.2.1 ((G.sym _ _).mp e)
    have he : modest T ℓ (src s) v := by
      refine ⟨h.1.2.2.1,?_,?_⟩
      · exact (show mark G L x i v = L v from ite_eq_right hy).symm.trans h.1.2.2.2.2
      unfold ShortB50.modest
      rw [← Moves49.there s hy]
      exact h.2
    rw [ind_pos h,ind_pos he]
  rw [ind_neg h]
  exact ind_nonneg _

theorem cmp (u P R ℓ T : ℝ) (f : LState G L → ℝ) :
    loss u R ℓ T f ≤ ReduceB50.lost u P R ℓ T f := by
  rw [loss,ReduceB50.lost]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun v _ => ?_
  rw [← moves v (fun s t => ind (¬Good R ℓ T s) * (rate u v s * (f t - f s)^2))]
  refine sum_le_sum fun j _ => sum_le_sum fun s _ => ?_
  rw [← field_sq,mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  by_cases h : JointB50.Data P R ℓ T v s
  · rw [ind_neg (not_not.mpr (source s h.2))]
    exact ind_nonneg _
  rw [ind_pos h]
  exact (Copy50.indicator _ _).2

theorem joint (D : Hyp G A L P R ℓ W T K)
    (hban : ∀ y, ((univ \ L y).card : ℝ) + 1 ≤ ℓ^2)
    (hr : ∀ x i, regular G (mark G L x i) ℓ x)
    (hκ : 10000 ≤ κ) (hk : κ ≤ ℓ) (f : LState G L → ℝ)
    (hδ : δ ≤ Allowance50.cutoff (Fintype.card V) (exp ℓ) ℓ)
    (hm : Forms50.second (κ*ℓ) f ≤ δ * Rates49.energy (κ*ℓ) f) :
    loss (κ*ℓ) R ℓ T f ≤
      ReduceB50.weighted (κ*ℓ) P ℓ f + (2/ℓ) * Rates49.energy (κ*ℓ) f :=
  (cmp _ P _ _ _ f).trans (ApplyB50.joint D hban hr hκ hk f hδ hm)

end SourceB50
#print axioms SourceB50.source
#print axioms SourceB50.cmp
#print axioms SourceB50.joint
