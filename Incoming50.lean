module
public import JensenU50

@[expose] public section

/-! At an eligible root with no retained user of i, the chance of
missing i can be estimated from its long-list column. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Frame45 Independent44 Rare44 Marked44 Root44
open Roots50 Long50 Usage50 AtomBudget50
namespace Incoming50
set_option maxHeartbeats 1900000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
    {x : V} {ℓ K R : ℝ}

def shortUser (R ℓ : ℝ) (s : LState G L) (i : C) (y : V) :=
  small R ℓ s y ∧ s.1.val y = i

def blocked (R ℓ : ℝ) (s : LState G L) (i : C) (v : V) :=
  ∃ y ∈ G.nb v, shortUser R ℓ s i y

def high (R ℓ : ℝ) (s : LState G L) (i : C) (v : V) :=
  10*log ℓ < ∑ y ∈ G.nb v, z R ℓ s i y

lemma prob (hR : 1 ≤ R) (hl : 0 < ℓ) (v : Root G L x) (s : LState G L) (i : C)
    (hb : ¬blocked R ℓ s i v) (y : V) (hy : y ∈ G.nb v.1) :
    (Draw44.unif (eff L (cutoff R ℓ) s y) (Draw44.eff_nonempty L _ s y)).p i =
      z R ℓ s i y := by
  by_cases h : small R ℓ s y
  · have he : i ≠ s.1.val y := fun e => hb ⟨y,hy,h,e.symm⟩
    rw [z,ite_eq_right (fun hn => hn.2 h),Draw44.unif_p,
      eff_of_skip L _ ((skip_eq hR hl s y).mpr h)]
    simp [he]
  have hn : (G.nb y).Nonempty := ⟨v,(G.sym _ _).mp hy⟩
  rw [z,ite_eq_left ⟨hn,h⟩,Branch50.draw, Draw44.unif_p, Draw44.unif_p,
    eff_of_not_skip L _ (mt (skip_eq hR hl s y).mp h), Atom50.eff0]

lemma chance (hℓ : 10^36 ≤ ℓ) (hR : 1 ≤ R) (hc : 2 * cap R ≤ ℓ)
    (v : Root G L x) (s : LState G L) (i : C)
    (hb : ¬blocked R ℓ s i v) (hh : ¬high R ℓ s i v) :
    1/ℓ^20 ≤ Xm L (cutoff R ℓ) (G.nb v.1) s v.1 i := by
  have hl : 0 < ℓ := by linarith
  let m := cutoff R ℓ
  let A := G.nb v.1
  have him : i ∈ rootSet L m A s v.1 := by
    rw [mem_rootSet]
    refine ⟨by rw [v.2.2.2.2.2]; exact mem_univ _,?_,?_⟩
    · simp [A]
    intro y hy he
    have hh := (mem_skips L m).mp hy
    exact hb ⟨y,hh.1,(skip_eq hR hl s y).mp hh.2,he.symm⟩
  rw [Xm,ite_eq_left him]
  have he : ∀ q ∈ qs L m A s, q.p i ≤ 1/2 := by
    intro q hq
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hq
    exact (prob hR hl v s i hb y (mem_toList.mp hy)).trans_le
      ((capped hR hl s i y).trans (AtomBudget50.ratio hℓ hc))
  refine le_trans ?_ (Coupon.budget_miss _ i he)
  have hp : Coupon.budget (qs L m A s) i ≤ 2 * ∑ y ∈ A, z R ℓ s i y := by
    rw [Coupon.budget,qs,List.map_map,← List.sum_toFinset _ A.nodup_toList,A.toList_toFinset,mul_sum]
    refine sum_le_sum fun y hy => ?_
    simp only [Function.comp_apply,Coupon.cost]
    unfold m
    rw [prob hR hl v s i hb y hy]
    have h0 := (bounds R ℓ s i y).1
    have h1 := (capped hR hl s i y).trans (AtomBudget50.ratio hℓ hc)
    linarith only [mul_le_mul_of_nonneg_left h1 h0]
  have h1 : 1/ℓ^20 = exp (-(20*log ℓ)) := by
    rw [exp_neg,← one_div]
    rw [← exp_log (pow_pos hl 20),log_pow]
    norm_num
  rw [h1,exp_le_exp]
  have h2 : (∑ y ∈ A, z R ℓ s i y) ≤ 10*log ℓ := le_of_not_gt hh
  exact neg_le_neg (hp.trans (by linarith only [h2]))

end Incoming50
#print axioms Incoming50.chance
