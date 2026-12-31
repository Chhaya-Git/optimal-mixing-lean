module
public import Column50

@[expose] public section

/-! The output condition follows from two empirical bounds, one
on the number of very short lists and one on colour usage. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Frame45 Independent44 Rare44 Redraw48
open AtomBudget50 RootFlow50 Long50 Usage50 Burden50 Column50
open Moves49 Rates49
namespace BudgetFlow50
set_option maxHeartbeats 2000000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {ℓ K R : ℝ}

lemma numbers {n a b c : ℝ} (hl : 10^36 ≤ ℓ) (hn : 0 ≤ n)
    (ha : ℓ^3 * a ≤ n) (hb : 100000*c^2*b ≤ ℓ*n) :
    20000*ℓ * (3*ℓ*a+n*(1/ℓ^2)+(c/ℓ)^2*b) ≤ n := by
  have hp : 0 < ℓ := by linarith
  field_simp
  linarith only [ha,hb,mul_le_mul_of_nonneg_right (show 100000 ≤ ℓ by linarith) hn]

theorem good (H : Frame G L ℓ K) (hR : 1 ≤ R) (hc : 2 * cap R ≤ ℓ)
    (h : Induced G A) (ht : Cut A (Fintype.card C) R ℓ)
    (s : LState G L) (hs : Budget R ℓ s) (x : V) : Flow50.Good ℓ x s := by
  have hl := H.pos
  have h1 : 1 ≤ ℓ := by linarith [H.min]
  let w y := min (3*ℓ) (estimate A R ℓ s y)
  refine ⟨w, fun y => ⟨le_min (by positivity) (estimate_nn hl.le _ _ _ _),min_le_left _ _⟩,?_,
    fun v y hy => le_min (upper h1 _) (local_bound H hR hc h s hy)⟩
  have ha : ℓ^3 * mass (many R ℓ s) ≤ Fintype.card V := by
    have p := mul_le_mul_of_nonneg_left (Long50.count H R s) (pow_nonneg hl.le 3)
    linarith only [p,hs.1]
  have hb := Column50.total hR hl s hs.2 ht
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ)
    (fun y _ => min_le_right (3*ℓ) (estimate A R ℓ s y))) (by positivity : 0 ≤ 20000*ℓ)).trans ?_
  simp only [estimate,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
  exact numbers H.min (Nat.cast_nonneg _) ha hb

def ordinary (G : Network V) (L : V → Finset C) (R ℓ : ℝ) :=
  mass (fun s : LState G L => ¬Budget R ℓ s) ≤ 1/16 * Fintype.card (LState G L)

def weighted (u R ℓ : ℝ) (f : LState G L → ℝ) :=
  ∑ x, ∑ i : ↥(L x), part (field (x:=x) (i:=i) u f) (fun s => ¬Budget R ℓ s)

variable (H : Frame G L ℓ K) (hR : 1 ≤ R) (hc : 2 * cap R ≤ ℓ)
    (h : Induced G A) (ht : Cut A (Fintype.card C) R ℓ)
include H hR hc h ht

theorem unmarked (hs : ordinary G L R ℓ) (x : V) : Flow50.ordinary G L ℓ x :=
  (mass_mono fun s he h' => he (good H hR hc h ht s h' x)).trans hs

theorem marked (hban : ∀ y, ((univ \ L y).card : ℝ) + 1 ≤ ℓ^2)
    (u : ℝ) (f : LState G L → ℝ) : Flow50.weighted u ℓ f ≤ weighted u R ℓ f := by
  refine sum_le_sum fun x _ => sum_le_sum fun i _ => sum_le_sum fun s _ =>
    mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  by_cases he : Budget R ℓ s
  · rw [ind_neg (not_not.mpr (good (Moves49.frame H hban x i) hR hc h ht s he x))]
    exact ind_nonneg _
  rw [ind_pos he]
  exact (Copy50.indicator (fun t => ¬Flow50.Good ℓ x t) s).2

end BudgetFlow50
#print axioms BudgetFlow50.good
#print axioms BudgetFlow50.marked
