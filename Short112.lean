module
public import Cost112
public import Positive84

@[expose] public section

/-! Compare uniform coverage with a smaller alphabet to the original
coupon probability. An empty set can instead use a one-element alphabet. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {ℓ r : ℝ} {k m : ℕ}
open Draw84

theorem Scale.deck_step112 (H : Scale d q ℓ r) (hk : 2 ≤ k) (hu : k ≤ q) :
    log (p d (k-1)) - log (p d k) ≤ (tol q)^3/25 := by
  have hd : q ≤ d := by
    have ha : (q:ℝ) ≤ d := by linarith only [H.dp,H.qp]
    exact_mod_cast ha
  have ht := (H.small_uniform112 hk hu).trans H.tiny_uniform112
  have ha := pow_le_one₀ H.tol_bounds.1.le H.tol_bounds.2.1 (n:=3)
  have h := uniform_step112 hk (hu.trans hd) (by linarith only [ht,ha])
  linarith only [h,ht]

theorem Scale.deck112 (H : Scale d q ℓ r) (hk : 1 ≤ k) (hm : k ≤ m) (hu : m ≤ q) :
    log (p d k) - log (p d m) ≤ ((m:ℝ)-k)*((tol q)^3/25) := by
  induction m,hm using Nat.le_induction with
  | base => simp
  | succ m h ih =>
    have hs := H.deck_step112 (show 2 ≤ m+1 by omega) hu
    rw [Nat.add_sub_cancel] at hs
    rw [Nat.cast_succ]
    linarith only [hs,ih (by omega)]

theorem needs_row_bound112 {t : Cell q → ℝ} (ht : Law t) (I : Finset (Fin q)) (hd : 0 < d) :
    chance (d:=d) (needs111 I) (lineRow t) ≤ p d (max 1 I.card) := by
  rcases I.eq_empty_or_nonempty with h|h
  · subst I
    rw [card_empty,max_eq_left (by omega)]
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    rw [p_succ_cover (k:=0),cover_empty]
    exact chance_le (lineRow_law ht) _
  rw [max_eq_right (card_pos.mpr h)]
  refine le_trans (le_of_eq ?_) (rowHit_uniform ht d h)
  unfold rowHit chance
  rw [← Equiv.sum_comp (joinWords111 d q),Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  have he (y : Fin d → Fin q) :
      rowEvent I 0 (joinWords111 d q (x,y)) ↔ needs111 I x := by
    simp [rowEvent,needs111,joinWords111]
  by_cases hx : needs111 I x
  · simp only [wordWeight,ite_eq_left hx,he]
    exact Fintype.prod_sum (fun k j => t (x k,j))
  simp [wordWeight,he,hx]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.deck112
#print axioms PaperB.Overlap107.needs_row_bound112
