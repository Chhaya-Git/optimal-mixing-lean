module
public import Select129
public import Factor129
public import Split129

@[expose] public section

/-! Divide out the choice of initial outgoing port in each row.
This argument works with any weights on the pairing space. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Filter
set_option maxHeartbeats 1600000

theorem conversion129 {d n k : ℕ} (h : Even (n*d)) (σ : space125 d n) (r : Fin k → ℕ) :
    (all129 (lengths129 r) d n σ : ℝ) / mult129 r =
      ∏ i : Fin k, ((counts127 d n σ i.val).descFactorial (r i):ℝ) := by
  let p := mate115 (deal125 h) σ
  have hs := select129 (Fin n) p (mate_involutive115 (deal125 h) σ) k r
  have he : all129 (lengths129 r) d n σ =
      ∏ i : Fin k, ((cycles127 p i.val).card.descFactorial (r i) *
        (2*(i.val+1))^(r i)) := by
    rw [all129,dite_eq_left h,←hs]
    refine card_equiv (rows129 (lengths129 r) (Fin n) d) fun x => ?_
    simp only [mem_filter,mem_univ,true_and]
    rfl
  rw [div_eq_iff (mult_pos129 r).ne',he,mult129,Nat.cast_prod,←prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [counts127,dite_eq_left h,Nat.cast_mul,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]

theorem reduction129 {d : ℕ} (P : ∀ n, space125 d n → ℝ) (a : ℕ → ℝ)
    (h : ∀ (k : ℕ) (r : Fin k → ℕ),
      Tendsto (fun n => ∑ σ, P n σ * (all129 (lengths129 r) d n σ : ℝ))
        (evenSizes115 d) (nhds ((∏ i : Fin k, (a i.val)^(r i)) * mult129 r))) :
    mixed126 (evenSizes115 d) P (counts127 d) a := by
  intro k r
  have he := (h k r).div_const (mult129 r)
  rw [mul_div_cancel_right₀ _ (mult_pos129 r).ne'] at he
  refine he.congr' ?_
  filter_upwards [even_eventually125 d] with n hn
  rw [sum_div]
  refine sum_congr rfl fun σ _ => ?_
  rw [mul_div_assoc,conversion129 hn]
  rfl

end PaperB.Overlap107
#print axioms PaperB.Overlap107.conversion129
#print axioms PaperB.Overlap107.reduction129
