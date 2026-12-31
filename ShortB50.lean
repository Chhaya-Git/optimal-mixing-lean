module
public import ClassesB50

@[expose] public section

/-! Near-average colours force positive density of lists of
length at most Tℓ. Each site contributes at most one to the total. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Frame45 Independent44 Rare44 Redraw48
open AtomBudget50 Long50 Incoming50 ObserveU50
open SparseS50 SelectS50 PredictS50 Roots50 Usage50
open Draw44 (expect)
namespace ShortB50
set_option maxHeartbeats 2000000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {x y : V} {ℓ K R P T W : ℝ}

open QuotaB50 SiteB50 CoverB50 BalanceB50

def modest (T ℓ : ℝ) (s : LState G L) (v : V) := ((act L s v).card:ℝ) ≤ T*ℓ

def score (R ℓ T : ℝ) (x : V) (s : LState G L) (i : C) (v : V) :=
  ind (modest T ℓ s v) * proj R ℓ x i v s

lemma pay (h : Column50.Induced G A) (hT : 1 ≤ T) (hl : 0 < ℓ) (x : V)
    (R : ℝ) (s : LState G L) (i : C) :
    predicted R ℓ x s i ≤ (∑ v, score R ℓ T x s i v) +
      mass (avoid A (block s i)) * (1/(T*ℓ)) := by
  rw [predicted,mass,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  unfold score
  by_cases hm : modest T ℓ s v
  · rw [ind_pos hm,one_mul]
    exact le_add_of_nonneg_right (mul_nonneg (ind_nonneg _) (by positivity))
  rw [ind_neg hm,zero_mul,zero_add]
  rcases (p_bound R ℓ x s i v).1.eq_or_lt with he|he
  · exact he.symm.trans_le (mul_nonneg (ind_nonneg _) (by positivity))
  rw [ind_pos (supported h x s i v he),one_mul]
  exact (p_bound R ℓ x s i v).2.trans ((Atom50.list_cap s v i).trans
    (one_div_le_one_div_of_le (by positivity) (le_of_not_ge hm)))

lemma score_bound (x : V) (R ℓ T : ℝ) (s : LState G L) :
    (∑ i, ∑ v, score R ℓ T x s i v) ≤ mass (modest T ℓ s) := by
  rw [sum_comm]
  refine sum_le_sum fun v _ => ?_
  unfold score
  rw [← mul_sum]
  exact mul_le_of_le_one_right (ind_nonneg _) ((sum_le_sum fun i _ =>
    (p_bound R ℓ x s i v).2).trans_eq (Branch50.draw s v).total)

theorem density (H : Frame G L ℓ K) (hn : exp ℓ ^ 6 ≤ Fintype.card V)
    (s : LState G L) (hf : few R ℓ s) (hb : balance R ℓ x s)
    (h : Column50.Induced G A) (hR : 1 ≤ R) (hw : 1/ℓ ≤ W) (hw' : W ≤ 1/16)
    (hT : 1 ≤ T) (hc : cover A (Fintype.card C) R ℓ W T)
    (hi : mass (isolated G) ≤ (Fintype.card V:ℝ)/ℓ) :
    7 * (Fintype.card V:ℝ)/1024 ≤ mass (modest T ℓ s) := by
  have h1 (i : C) : ind (near W s i) * (7 * mean V C/512) ≤
      ∑ v, score R ℓ T x s i v := by
    by_cases he : near W s i
    · rw [ind_pos he,one_mul]
      have hm : 3 * mean V C/4 ≤ (block s i).card := by
        refine le_trans ?_ he
        have h0 : 0 ≤ mean V C := by unfold mean; positivity
        linarith only [h0,mul_le_mul_of_nonneg_right hw' h0]
      have h2 := ClassesB50.projected H hn s hf hb i hm
      have h3 := (pay h hT H.pos x R s i).trans (add_le_add le_rfl
        ((hc _ (independent h s i)).2 he))
      change predicted R ℓ x s i ≤ (∑ v, score R ℓ T x s i v) + mean V C/512 at h3
      linarith only [h2,h3]
    rw [ind_neg he,zero_mul]
    exact sum_nonneg fun _ _ => mul_nonneg (ind_nonneg _) (p_bound _ _ _ _ _ _).1
  have h2 := (sum_le_sum (s:=univ) fun i _ => h1 i).trans (score_bound x R ℓ T s)
  rw [← sum_mul] at h2
  have h3 := ClassesB50.half H hn s hf hb h hR hw hc hi
  unfold mass at h2 h3 ⊢
  linarith only [h2,h3]

end ShortB50
#print axioms ShortB50.density
