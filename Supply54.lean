module
public import Density54

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Rare44 Redraw48 Moves49 Rates49 Lift52
open SparseS50 SourceB50 SelectS50 Incoming50 BulkB50 JointB50
namespace Background54
set_option maxHeartbeats 1500000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
    {b u P R T ℓ : ℝ} {x : V} {i : C} {s t : LState G L}


omit [Fintype C] in
lemma touch (hd : ∀ x, ((G.nb x).card : ℝ) ≤ exp ℓ) (t : LState G L) (i : C) :
    (∑ x, ∑ y ∈ G.nb x, ind (t.1.val y = i)) ≤ exp ℓ * mass (fun y => t.1.val y = i) := by
  have e := Star53.rev G (fun x _ => ind (t.1.val x = i))
  unfold Star53.edges at e
  rw [e,mass,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hd _) (ind_nonneg _)

lemma margin (V : Type*) [Fintype V] (hl : 10 ≤ ℓ) :
    (1+exp ℓ)*SparseS50.beta V ℓ ≤ (Fintype.card V:ℝ)/512 := by
  rw [SparseS50.beta,← mul_div_assoc]
  have h₁ : 0 < ℓ := by linarith
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have he : 1 ≤ exp ℓ := Real.one_le_exp_iff.mpr h₁.le
  have ha : (10:ℝ)^4 ≤ ℓ^4 := pow_le_pow_left₀ (by norm_num) hl _
  have hh : (1+exp ℓ)*512 ≤ exp ℓ*ℓ^4 := by
    nlinarith only [he,mul_le_mul_of_nonneg_left ha (exp_pos ℓ).le]
  linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))]

theorem sufficient (hb : 0 < b) (ht : b ≤ T*ℓ) (hk : kernel i b s t ≠ 0)
    (hl : 10 ≤ ℓ) (hr : 1 ≤ R) (hp : R*(1+b) ≤ ℓ)
    (hd : ∀ x, ((G.nb x).card : ℝ) ≤ exp ℓ)
    (hg : Good R ℓ T s) : enough b T ℓ t i := by
  have h := sum_le_sum (s:=univ) (fun x _ => pointwise hb ht hk x)
  rw [sum_add_distrib,sum_add_distrib] at h
  have ha := mul_le_mul_of_nonneg_left (few_users hb hk (by linarith) hr hp hg.1)
    (by positivity : 0 ≤ 1+exp ℓ)
  have hc := ha.trans (margin V hl)
  have he := touch hd t i
  have hgood := hg.2
  unfold enough
  unfold mass at hgood hc he ⊢
  linarith only [h,hgood,hc,he]
#print axioms sufficient
end Background54
