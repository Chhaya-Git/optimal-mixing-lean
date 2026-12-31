module
public import Frame105

@[expose] public section
/-! The number of exceptional rows uses the expansion of the ambient graph,
and does not require any upper bound on the mean list length. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Rare44 Redraw48
open AtomBudget50 Long50 Incoming50 ObserveU50
open SparseS50 SelectS50 RowS50
open Draw44 (expect)
namespace High105
set_option maxHeartbeats 2000000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {x y : V} {ℓ K R P B : ℝ}

section
open MomentG50 RowsG50
private lemma many105 (H : Frame G L ℓ K) (h : Column50.Induced G A)
    (hb : Centred45.residual A (exp ℓ)) (p : V → ℝ) (hu : Copy50.unitTest p) (b : ℝ)
    (ha : exp ℓ / Fintype.card V * (∑ y, p y) + exp ℓ/(4*ℓ^3) ≤ b) :
    mass (excess G p b) ≤ (Fintype.card V:ℝ)/ℓ^18 := by
  let n := (Fintype.card V:ℝ)
  let c := exp ℓ/n * ∑ y, p y
  let D v := (∑ y ∈ A.nb v, p y) - c
  have hp : 0 < ℓ := by linarith only [H.min]
  have h1 (v : V) : ind (excess G p b v) * (exp ℓ/(4*ℓ^3))^2 ≤ D v^2 := by
    by_cases he : excess G p b v
    · rw [ind_pos he,one_mul]
      have hh : b ≤ ∑ y ∈ A.nb v, p y := (le_of_lt he).trans
        (sum_le_sum_of_subset_of_nonneg (h.1 v) (fun y _ _ => (hu y).1))
      change c + _ ≤ _ at ha
      exact pow_le_pow_left₀ (by positivity) (by unfold D; linarith only [hh,ha]) _
    rw [ind_neg he,zero_mul]
    exact sq_nonneg _
  have h2 := (sum_le_sum (s:=univ) fun v _ => h1 v).trans (hb p)
  rw [← sum_mul] at h2
  have h3 : (∑ y, p y^2) ≤ n := by
    refine (sum_le_sum (g:=fun _ => (1:ℝ)) fun y _ => ?_).trans_eq (by simp [n])
    rw [sq]
    exact (mul_le_of_le_one_right (hu y).1 (hu y).2).trans (hu y).2
  apply le_of_mul_le_mul_right _ (show 0 < (exp ℓ/(4*ℓ^3))^2 by positivity)
  refine h2.trans ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_)
  change 100*exp ℓ*n ≤ n/ℓ^18 * _
  have hn : 0 ≤ n := Nat.cast_nonneg _
  field_simp
  linarith only [mul_le_mul_of_nonneg_right (MarginU50.power H.min (by decide : 24 ≤ 100)) hn,
    show 0 ≤ ℓ^24*n by positivity]

theorem row_count105 (H : Frame G L ℓ K) (h : Column50.Induced G A)
    (hb : Centred45.residual A (exp ℓ)) (hn : exp ℓ ^ 6 ≤ Fintype.card V)
    (s : LState G L) (hi : input B ℓ s) :
    mass (fun v => ¬good B ℓ s v) ≤ 2*((Fintype.card V:ℝ)/ℓ^18) := by
  let n := (Fintype.card V:ℝ)
  have hp : 0 < ℓ := by linarith only [H.min]
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hs : mass (singleton ℓ s) ≤ n/ℓ^18 := by
    refine many105 H h hb _ (Copy50.indicator _) _ ?_
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hi.2 (by positivity)) le_rfl) ?_
    change exp ℓ/n*(n/ℓ^4) + _ ≤ _
    field_simp
    linarith [H.min]
  have hc : mass (costly B ℓ s) ≤ n/ℓ^18 := by
    have hu : Copy50.unitTest (price s) := fun y =>
      ⟨(MomentG50.bounds s y).1.le,(MomentG50.bounds s y).2⟩
    refine many105 H h hb _ hu _ ?_
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hi.1 (by positivity)) le_rfl) ?_
    change exp ℓ/n*(n*B/ℓ) + _ ≤ _
    field_simp
    linarith only [H.min,le_self_pow₀ (by linarith [H.min] : 1 ≤ ℓ) (by decide : 2 ≠ 0)]
  rw [two_mul]
  refine le_trans ?_ (add_le_add hs hc)
  rw [mass,mass,mass,← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  by_cases h1 : singleton ℓ s v <;> by_cases h2 : costly B ℓ s v <;> simp [good,h1,h2,ind]

end


end High105
#print axioms High105.row_count105
