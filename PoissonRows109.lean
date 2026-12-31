module
public import PoissonSeries109
public import Hit107

@[expose] public section

/-! Poisson row coverage. We impose hits on rows R and misses on rows B.
Moving one row into the required set amounts to subtracting the event
that it is missed. The generating function then factors by induction.

This is a direct proof for word events. A related proof for the mixed
draw recurrence is in papers/B/verification/PaperBPoisson.lean, revision
344dcc27bcdaede07e4a26392821ec6f71188a80 of
magnusmhalldorsson/entropy-factorisation. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1500000
variable {q d : ℕ} {t : Cell q → ℝ} {R B : Finset (Fin q)}

def hitAvoid (R B : Finset (Fin q)) (z : Fin d → Cell q) :=
  rowEvent R 0 z ∧ ∀ i, (z i).1 ∉ B

theorem miss_rows_chance (ht : Law t) (B : Finset (Fin q)) (d : ℕ) :
    chance (d:=d) (hitAvoid ∅ B) t = (1 - ∑ j ∈ B, lineRow t j)^d := by
  let f := fun a : Cell q => if a.1 ∈ B then 0 else t a
  have hw (z : Fin d → Cell q) :
      wordWeight (hitAvoid ∅ B) t z = ∏ i, f (z i) := by
    by_cases h : ∀ i, (z i).1 ∉ B
    · have he : hitAvoid ∅ B z := ⟨by simp [rowEvent],h⟩
      rw [wordWeight,ite_eq_left he]
      exact prod_congr rfl fun i _ => (ite_eq_right (h i)).symm
    have he : ¬ hitAvoid ∅ B z := fun hz => h hz.2
    rw [wordWeight,ite_eq_right he]
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact (prod_eq_zero (mem_univ i) (by simp [f,hi])).symm
  have hm : ∑ a, f a = 1 - ∑ j ∈ B, lineRow t j := by
    rw [Fintype.sum_prod_type,←sum_compl_add_sum B]
    have h₁ (j : Fin q) (hj : j ∈ Bᶜ) : ∑ k, f (j,k) = lineRow t j := by
      simp [f,mem_compl.mp hj,lineRow]
    have h₂ (j : Fin q) (hj : j ∈ B) : ∑ k, f (j,k) = 0 := by simp [f,hj]
    rw [sum_congr rfl h₁,sum_congr (s₁:=B) rfl h₂,sum_const_zero,add_zero]
    exact eq_sub_of_add_eq ((sum_compl_add_sum B _).trans (lineRow_law ht).total)
  unfold chance
  simp_rw [hw]
  rw [← Fintype.prod_sum (fun _ : Fin d => f),hm,prod_const,card_univ,Fintype.card_fin]

theorem hitAvoid_insert (t : Cell q → ℝ) (R B : Finset (Fin q)) (j : Fin q) (d : ℕ) :
    chance (d:=d) (hitAvoid (insert j R) B) t =
    chance (d:=d) (hitAvoid R B) t - chance (d:=d) (hitAvoid R (insert j B)) t := by
  unfold chance
  rw [←sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  have h₁ : hitAvoid (insert j R) B z ↔ hitAvoid R B z ∧ ∃ i, (z i).1 = j := by
    simp only [hitAvoid,rowEvent,Pi.zero_apply,lt_self_iff_false,false_or,forall_mem_insert]
    tauto
  have h₂ : hitAvoid R (insert j B) z ↔ hitAvoid R B z ∧ ¬∃ i, (z i).1 = j := by
    simp only [hitAvoid,mem_insert,not_or,not_exists,forall_and]
    tauto
  by_cases h : ∃ i, (z i).1 = j
  · simp [wordWeight,h₁,h₂,h]
  simp [wordWeight,h₁,h₂,h]

theorem poisson_hit_avoid (ht : Law t) (m : ℝ) (R B : Finset (Fin q))
    (hd : Disjoint R B) :
    HasSum (fun k => poissonWt m k * chance (d:=k) (hitAvoid R B) t)
      (exp (-m*(∑ j ∈ B,lineRow t j)) * ∏ j ∈ R, (1-exp (-m*lineRow t j))) := by
  induction R using Finset.induction_on generalizing B with
  | empty =>
    simp only [miss_rows_chance ht,prod_empty,mul_one]
    have h := poisson_power m (1 - ∑ j ∈ B, lineRow t j)
    rw [show m*(1-(∑ j ∈ B,lineRow t j)-1) = -m*(∑ j ∈ B,lineRow t j) by ring] at h
    exact h
  | @insert j R hj ih =>
    have hj' : j ∉ B := fun e => disjoint_left.mp hd (mem_insert_self _ _) e
    have h : Disjoint R B := hd.mono_left (subset_insert j R)
    have h' : Disjoint R (insert j B) := by
      refine disjoint_left.mpr fun i hi hi' => ?_
      rcases mem_insert.mp hi' with e|e
      · exact hj (e ▸ hi)
      exact disjoint_left.mp h hi e
    have he := (ih B h).sub (ih (insert j B) h')
    rw [sum_insert hj',mul_add,exp_add] at he
    rw [prod_insert hj]
    simp_rw [hitAvoid_insert t R B j,mul_sub]
    convert he using 1
    ring

theorem poisson_row_sum (ht : Law t) (m : ℝ) (R : Finset (Fin q)) :
    HasSum (fun k => poissonWt m k * rowHit t k R)
      (∏ j ∈ R, (1-exp (-m*lineRow t j))) := by
  have h := poisson_hit_avoid ht m R ∅ (disjoint_empty_right _)
  have he (k : ℕ) : (hitAvoid (d:=k) R ∅) = rowEvent R 0 := by
    funext z
    simp [hitAvoid]
  simpa only [he,sum_empty,mul_zero,exp_zero,one_mul,rowHit] using h

theorem poisson_rows (ht : Law t) (d : ℕ) (R : Finset (Fin q)) {m u : ℝ}
    (hm : 0 ≤ m) (hu : 0 ≤ u) :
    (∏ j ∈ R, (1-exp (-m*lineRow t j))) - exp (m*(exp u-1)-u*d) ≤ rowHit t d R :=
  poisson_compare hm hu d (f:=fun k => rowHit t k R)
    (monotone_nat_of_le_succ (fun k => rowHit_step ht k R))
    (rowHit_nonneg ht d R) (fun _ => chance_le ht _) (poisson_row_sum ht m R)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.miss_rows_chance
#print axioms PaperB.Overlap107.hitAvoid_insert
#print axioms PaperB.Overlap107.poisson_hit_avoid
#print axioms PaperB.Overlap107.poisson_row_sum
#print axioms PaperB.Overlap107.poisson_rows
