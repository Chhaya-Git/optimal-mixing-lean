module
public import Price53
public import SourceB50

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Rare44 Redraw48 Moves49 Rates49 Lift52
open SparseS50 SourceB50 SelectS50 Incoming50 BulkB50 JointB50
namespace Background54
set_option maxHeartbeats 1500000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
    {b u P R T ℓ : ℝ} {x : V} {i : C} {s t : LState G L}


lemma record {x : V} {b : ℝ} (hb : 0 < b) (hk : kernel i b s t ≠ 0)
    (ht : t.1.val x = i) : s.1.val x = i ∧ ((act L s x).card:ℝ) < 1+b := by
  have h : Lift52.frame i s t := by
    by_contra e
    exact hk (ite_eq_right e)
  have hx := retained h ((user t i x).mpr ht)
  refine ⟨(user s i x).mp hx,?_⟩
  by_contra! hh
  have hh' : b ≤ ((act L s x).card:ℝ)-1 := by linarith
  have hn : ((act L s x).card:ℝ)-1 ≠ 0 := (hb.trans_le hh').ne'
  apply hk
  rw [kernel,ite_eq_left h]
  refine prod_eq_zero hx ?_
  rw [ht,coin,ite_eq_left rfl,hold,actRate,max_eq_right hh',mul_one_div,div_self hn,sub_self]

lemma growth {x : V} (hk : kernel i b s t ≠ 0) :
    (act L t x).card ≤ (act L s x).card+1 := by
  have h : Lift52.frame i s t := by
    by_contra e
    exact hk (ite_eq_right e)
  apply (card_le_card (t := insert i (act L s x)) ?_).trans (card_insert_le _ _)
  intro j hj
  rcases eq_or_ne j i with a|a
  · exact mem_insert.mpr (Or.inl a)
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hj
  refine mem_insert.mpr (Or.inr (mem_filter.mpr ⟨h₁,?_⟩))
  intro y hy e
  apply h₂ y hy
  rw [(frame_iff ..).mp h y (fun h₀ => a (e.trans ((user s i y).mp h₀)))]
  exact e


lemma few_users (hb : 0 < b) (hk : kernel i b s t ≠ 0) (hl : 0 < ℓ) (hr : 1 ≤ R)
    (hp : R*(1+b) ≤ ℓ) (hd : few R ℓ s) : mass (fun y => t.1.val y = i) ≤
      SparseS50.beta V ℓ := by
  refine le_trans ?_ (hd i)
  refine sum_le_sum fun y _ => ?_
  by_cases he : t.1.val y = i
  · obtain ⟨a,h⟩ := record hb hk he
    have hh : shortUser R ℓ s i y := by
      refine ⟨?_,a⟩
      rw [Long50.small,div_lt_div_iff₀ hl (size s y),one_mul]
      exact (mul_lt_mul_of_pos_left h (by linarith : 0 < R)).trans_le hp
    rw [ind_pos he,ind_pos hh]
  rw [ind_neg he]
  exact ind_nonneg _

end Background54
