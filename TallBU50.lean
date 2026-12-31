module
public import HeightBU50

@[expose] public section

/-! The lower cutoff controls the support and every far column set. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TiltBO50 ScalarBO50 BandsBR50 ActivateBR50 ScopeH50
namespace TallBU50
set_option maxHeartbeats 1800000
variable {V : Type*} [Fintype V] {G : Network V}
    {a b p f g y u : V → ℝ} {X Y S T : Finset V}
    {n d m k q : ℕ} {ℓ r D A B L z : ℝ} {x w : V} {σ : ℝ} {i j : ℤ}

open HeightBU50

structure Tall (u : V → ℝ) (ℓ : ℝ) : Prop where
  norm : energy u ≤ 1024*Fintype.card V
  lower : ∀ x, u x ≠ 0 → ℓ^6 ≤ |u x|

def mark (u : V → ℝ) (x : V) := if u x = 0 then (0:ℝ) else 1

def pool (u : V → ℝ) (k : ℕ) (i : ℤ) :=
  univ.filter fun x => k*scale i < |u x|

lemma pool_sum (u : V → ℝ) (k : ℕ) (i : ℤ) :
    (k:ℝ)^2 * scale i^2 * (pool u k i).card ≤ energy u := by
  rw [← mul_pow,mul_comm _ (↑(pool u k i).card:ℝ),← nsmul_eq_mul,← sum_const]
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg
    (subset_univ (pool u k i)) (fun _ _ _ => sq_nonneg _))
  exact fun x hx => (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (pos _).le)
    (mem_filter.mp hx).2.le 2).trans_eq (sq_abs _)

lemma pool_total (u : V → ℝ) (hk : 0 < k) :
    ∑ i ∈ levels u, scale i^2 * ((k:ℝ)^2 * (pool u k i).card) ≤ 2*energy u := by
  have he (i : ℤ) : scale i^2 * ((k:ℝ)^2 * (pool u k i).card) =
      ∑ x, if k*scale i < |u x| then scale i^2*(k:ℝ)^2 else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul];unfold pool;ring
  simp only [he]
  rw [sum_comm,energy,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_filter,← sum_mul]
  refine (mul_le_mul_of_nonneg_right (geometric _ (t:=|u x|/k) (fun _ h =>
    (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm];exact (mem_filter.mp h).2.le)))
    (sq_nonneg _)).trans_eq ?_
  rw [div_pow,sq_abs]
  field_simp

omit [Fintype V] in
lemma mark_entry (u : V → ℝ) (x : V) : mark u x*u x=u x := by
  unfold mark
  split <;>simp_all

lemma mark_total (u : V → ℝ) : total (mark u) u = energy u := by
  unfold total energy
  simp only [pow_two,← mul_assoc,mark_entry]

omit [Fintype V] in
lemma mark_bounds (u : V → ℝ) (x : V) : 0 ≤ mark u x ∧ mark u x ≤ 1 := by
  unfold mark;split <;>simp

variable (H : Data (Fintype.card V) d ℓ) (W : Tall u ℓ)
include H W

lemma sparse : (d/(Fintype.card V:ℝ))*(∑ x, mark u x) ≤ 10000*((d:ℝ)/ℓ^4) := by
  have hp := H.hℓ
  have hd := H.hd
  have hn := H.hn
  have hi (x : V) : ℓ^4*mark u x ≤ u x^2 := by
    unfold mark
    split
    · simp only [mul_zero,sq_nonneg]
    rename_i h
    rw [mul_one]
    exact (pow_le_pow_right₀ (by linarith [H.hl] : 1 ≤ ℓ)
      (by decide : 4 ≤ 12)).trans (by
        simpa only [sq_abs,← pow_mul,show 6*2=12 by decide] using
          pow_le_pow_left₀ (by positivity) (W.lower x h) 2)
  have he := (sum_le_sum (s:=univ) fun x _ => hi x).trans W.norm
  rw [← mul_sum] at he
  field_simp
  linarith only [he,hn]

end TallBU50
#print axioms TallBU50.pool_total
