module
public import Applied52

@[expose] public section

noncomputable section
open scoped Classical
open Finset PaperB
namespace Star53
set_option maxHeartbeats 1300000
variable {V : Type*} [Fintype V] {G : Network V}


/-! The edge denominator is a positive semidefinite multiplier.
Use a geometric expansion rather than an integral. -/
open Filter Topology

def Q (A : V → V → ℝ) (z : V → ℝ) := ∑ x, ∑ y, A x y * z x * z y
def scale (A : V → V → ℝ) (p : V → ℝ) :=
  fun x y => A x y / (1 - p x - p y)

lemma vanish (A : V → V → ℝ) {r : V → ℝ} (hr : ∀ x, 0 ≤ r x ∧ r x < 1) (z : V → ℝ) :
    Tendsto (fun n : ℕ => Q A (fun x => z x * r x ^ n)) atTop (𝓝 0) := by
  have hh (x : V) : Tendsto (fun n : ℕ => z x * r x ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x:=z x)).mul (tendsto_pow_atTop_nhds_zero_of_lt_one
        (hr x).1 (hr x).2)
  have hu (x y : V) : Tendsto (fun n : ℕ => A x y * (z x * r x ^ n) * (z y * r y ^ n))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using ((tendsto_const_nhds (x:=A x y)).mul (hh x)).mul (hh y)
  have h := tendsto_finsetSum (univ : Finset V) (fun x _ =>
    tendsto_finsetSum (univ : Finset V) (fun y _ => hu x y))
  simpa only [Q,sum_const_zero] using h

theorem schur {A : V → V → ℝ} (hA : ∀ z, 0 ≤ Q A z)
    {p : V → ℝ} (hp : ∀ x, 0 ≤ p x ∧ p x < 1/2) (z : V → ℝ) :
    0 ≤ Q (scale A p) z := by
  let r := fun x => p x / (1 - p x)
  have hd (x) : 0 < 1 - p x := by linarith [(hp x).2]
  have hr (x) : 0 ≤ r x ∧ r x < 1 :=
    ⟨div_nonneg (hp x).1 (hd x).le, (div_lt_one (hd x)).mpr (by linarith [(hp x).2])⟩
  have step (g : V → ℝ) : Q (scale A p) (fun x => g x * r x) ≤ Q (scale A p) g := by
    apply sub_nonneg.mp
    refine (hA (fun x => g x / (1 - p x))).trans (le_of_eq ?_)
    unfold Q scale r
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    have h : 0 < 1 - p x - p y := by linarith [(hp x).2,(hp y).2]
    field_simp [(hd x).ne',(hd y).ne',h.ne']
    ring
  refine le_of_tendsto (vanish (scale A p) hr z) (Eventually.of_forall ?_)
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ,← mul_assoc]
    exact (step (fun x => z x * r x ^ n)).trans ih

theorem shift {A : V → V → ℝ} {a l : ℝ} (ha : 0 ≤ a)
    (hA : ∀ z, -a * (∑ x, z x ^ 2) ≤ Q A z)
    {p : V → ℝ} (hp : ∀ x, 0 ≤ p x ∧ p x ≤ l) (hl : l < 1/2) (z : V → ℝ) :
    -(a / (1 - 2*l)) * (∑ x, z x ^ 2) ≤ Q (scale A p) z := by
  let B := fun x y => A x y + if x = y then a else 0
  have hB (g : V → ℝ) : 0 ≤ Q B g := by
    have e : Q B g = Q A g + a * ∑ x, g x ^ 2 := by
      simp only [Q,B,add_mul,sum_add_distrib,ite_mul,zero_mul,Fintype.sum_ite_eq,
        sq,mul_sum,mul_assoc]
    rw [e]; linarith only [hA g]
  have he := schur hB (p:=p) (fun x => ⟨(hp x).1,(hp x).2.trans_lt hl⟩) z
  have e : Q (scale B p) z = Q (scale A p) z +
      ∑ x, a / (1-p x-p x) * z x ^ 2 := by
    simp only [Q,B,scale,add_div,add_mul,sum_add_distrib,ite_div,zero_div,ite_mul,zero_mul,
      Fintype.sum_ite_eq,sq,mul_assoc]
  rw [e] at he
  have h : (∑ x, a / (1-p x-p x) * z x ^ 2) ≤ a/(1-2*l) * ∑ x, z x ^ 2 := by
    rw [mul_sum]
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left
      ha (by linarith) (by linarith [(hp x).2])) (sq_nonneg _)
  linarith only [h,he]

end Star53
#print axioms Star53.shift
