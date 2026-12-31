module
public import RoundBS50

@[expose] public section

/-! Starting from an arbitrary finite bound, the integer test yields the sharp required norm. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TiltBO50 ScalarBO50 SlotsBF50 EnsembleY50 RangeF50
namespace ResidualBS50
set_option maxHeartbeats 1800000
variable {V I : Type*} [Fintype V] [Fintype I] {G : Network V}
    {a b p f g y u : V → ℝ} {X Y S T : Finset V}
    {n d m k q : ℕ} {ℓ r D A B L z : ℝ} {x w σ : ℝ} {i j : ℤ}

open PolarBS50 RoundBS50

lemma crude (G : Network V) (r : ℝ) :
    quadratic G r (∑ i, ∑ j, |matrix G r i j|) := by
  intro f
  have h (i : V) : f i ^ 2 ≤ energy f :=
    single_le_sum (f:=fun t => f t ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _)
  simp only [form,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_))
  rw [abs_mul,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (by linarith only [h i,h j,sq_nonneg (|f i|-|f j|),sq_abs (f i),sq_abs (f j)])
    (abs_nonneg _)

lemma improve (H : test G d) (hn : 0 < (Fintype.card V:ℝ)) (ht : 10 ≤ x)
    (P : quadratic G (d/(Fintype.card V:ℝ)) ((x+1)*√(d:ℝ))) :
    quadratic G (d/(Fintype.card V:ℝ)) (x*√(d:ℝ)) := by
  intro f
  rcases (nonnegative f).eq_or_lt with h|h
  · exact (P f).trans_eq (by rw [← h,mul_zero,mul_zero])
  let z := √(1024*Fintype.card V/energy f)
  have hz : 0 < z := by unfold z;positivity
  have hv : energy (fun i => z*f i) = 1024*Fintype.card V := by
    rw [PolarBS50.scale]
    unfold z
    rw [sq_sqrt (by positivity),div_mul_cancel₀ _ h.ne']
  have he := approximate H ht P hv
  have heq (r : ℝ) : form G r (fun i => z*f i) (fun i => z*f i) = z^2*form G r f f := by
    simp only [form,mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [heq,abs_mul,abs_of_nonneg (sq_nonneg _),PolarBS50.scale,mul_left_comm _ (z^2)] at he
  exact le_of_mul_le_mul_left he (by positivity)

theorem apply (H : test G d) (hn : 0 < (Fintype.card V:ℝ)) (hd : 0 < d) :
    Centred45.residual G d := by
  let r := d/(Fintype.card V:ℝ)
  let K := ∑ i, ∑ j, |matrix G r i j|
  obtain ⟨t,ht⟩ := exists_nat_gt (K/√(d:ℝ))
  have ha : K ≤ (10+t)*√(d:ℝ) :=
    (div_le_iff₀ (by positivity)).mp (by linarith)
  have h₀ : quadratic G r ((10+t)*√(d:ℝ)) :=
    fun f => (crude G r f).trans (mul_le_mul_of_nonneg_right ha (nonnegative f))
  apply residual _ hd
  change quadratic G r _
  clear ht ha
  induction t with
  | zero => simpa using h₀
  | succ t ih =>
    rw [Nat.cast_succ,← add_assoc] at h₀
    exact ih (improve H hn (by simp) h₀)

end ResidualBS50
#print axioms ResidualBS50.apply
