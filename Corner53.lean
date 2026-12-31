module
public import Both53

@[expose] public section

noncomputable section
open scoped Classical
open Finset PaperB
namespace Star53
set_option maxHeartbeats 1300000
variable {V : Type*} [Fintype V] {G : Network V}


/-! The two cross terms at the vacant corner. Activities are bounded by z². -/
variable {z a b k : ℝ}

lemma mixed (ha : 0 ≤ a) (hb : 0 < b) (hz : 0 < z) (hbz : b ≤ z^2)
    (hk : 0 < k) (e g : ℝ) :
    a*b*(-e*g) ≤ z/2 * (a*k*e^2 + a*b*g^2/k) := by
  have hs : b*(-e*g) ≤ z/2*(k*e^2 + b*g^2/k) := by
    field_simp
    apply le_of_mul_le_mul_left _ hz
    nlinarith only [sq_nonneg (b*g + z*k*e),mul_le_mul_of_nonneg_left
      (sub_nonneg.mpr hbz) (mul_nonneg hb.le (sq_nonneg g))]
  simp only [div_eq_mul_inv] at hs ⊢
  linarith only [mul_le_mul_of_nonneg_left hs ha]

def share (A : Prop) (a b k g : ℝ) := if A then a*b*g^2/k else 0

lemma charge {A : Prop} (ha : 0 < a) (hb : 0 < b) (hz : 0 < z) (hbz : b ≤ z^2)
    (_hk : 0 ≤ k) (hl : A → a ≤ k) {e : ℝ} (he : ¬A → e = 0) (g : ℝ) :
    a*b*(-e*g) ≤ z/2 * (a*k*e^2 + share A a b k g) := by
  by_cases t : A
  · rw [share,ite_eq_left t]
    exact mixed ha.le hb hz hbz (ha.trans_le (hl t)) e g
  simp [he t,share,t]

def fee (A : Prop) (a b k e g : ℝ) := a*(1+k)*e^2 + share A a b k g

theorem corner {A B : Prop} {l : ℝ} (ha : 0 < a) (hb : 0 < b) (hz : 0 < z)
    (hu : z ≤ 1) (haz : a ≤ z^2) (hbz : b ≤ z^2)
    (hk : 0 ≤ k) (hl : 0 ≤ l) (hA : A → a ≤ k) (hB : B → b ≤ l)
    {e r : ℝ} (he : ¬A → e = 0) (hr : ¬B → r = 0) (f g : ℝ) :
    a*b*((f-e)*(g-r)) ≤ a*b*(f*g) + z/2*(fee A a b k e g + fee B b a l r f) := by
  have h₁ := charge ha hb hz hbz hk hA he g
  have h₂ := charge hb ha hz haz hl hB hr f
  have hz' : z^2 ≤ z := by nlinarith
  have h₃ := mul_le_mul_of_nonneg_left (hbz.trans hz') (mul_nonneg ha.le (sq_nonneg e))
  have h₄ := mul_le_mul_of_nonneg_left (haz.trans hz') (mul_nonneg hb.le (sq_nonneg r))
  have h₅ := mul_nonneg (mul_nonneg ha.le hb.le) (sq_nonneg (e-r))
  unfold fee
  linarith only [h₁,h₂,h₃,h₄,h₅]
def load (S : Finset V) (w : V → ℝ) (A : V → Prop) :=
  ∑ x ∈ S, if A x then w x else 0

omit [Fintype V] in
lemma share_sum (S : Finset V) (w : V → ℝ) (A : V → Prop)
    (hb : 0 ≤ b) (g : ℝ) :
    ∑ x ∈ S, share (A x) (w x) b (load S w A) g ≤ b*g^2 := by
  have e : (∑ x ∈ S, share (A x) (w x) b (load S w A) g)
      = load S w A * b * g^2 / load S w A := by
    simp only [share,load,sum_mul,sum_div,ite_mul,ite_div,zero_mul,zero_div]
  rw [e]
  by_cases h : load S w A = 0
  · rw [h,div_zero]
    positivity
  field_simp
  exact le_rfl

end Star53
