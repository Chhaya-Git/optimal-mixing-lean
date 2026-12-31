module
public import RowS50

@[expose] public section

/-! The spectral estimate controls roots with too many short
neighbours. This gains a factor d compared with counting incidences. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Frame45 Independent44 Rare44 Redraw48
open AtomBudget50 Long50 Incoming50 ObserveU50
open Draw44 (expect)
namespace SparseS50
set_option maxHeartbeats 2000000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {x y : V} {ℓ K R P : ℝ}

open RowS50

def beta (V : Type*) [Fintype V] (ℓ : ℝ) := (Fintype.card V:ℝ)/(exp ℓ * ℓ^4)
def tau (V : Type*) [Fintype V] (ℓ : ℝ) := (Fintype.card V:ℝ)/ℓ^16

lemma average {n p : ℝ} (hl : 10^36 ≤ ℓ) (hn : 0 < n) (h : p ≤ 2 * (n/ℓ^16)) :
    exp ℓ/n * p ≤ exp ℓ / (4*ℓ^3) := by
  have h1 : 1 ≤ ℓ := by linarith
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  field_simp
  linarith only [le_self_pow₀ h1 (by decide : 13 ≠ 0),hl]

lemma rare {n : ℝ} (hl : 10^36 ≤ ℓ) (hn : 0 ≤ n) :
    100 * exp ℓ * (2 * (n/ℓ^16)) ≤ n/(exp ℓ * ℓ^4)/16 * (exp ℓ/(4*ℓ^3))^2 := by
  have h1 : 1 ≤ ℓ := by linarith
  field_simp
  linarith only [mul_le_mul_of_nonneg_left
    (show 51200 ≤ ℓ^6 by linarith only [hl,le_self_pow₀ h1 (by decide : 6 ≠ 0)]) hn]

theorem sparse (H : Frame G L ℓ K) (h : Column50.Induced G A)
    (hb : Centred45.residual A (exp ℓ)) (hn : exp ℓ ^ 6 ≤ Fintype.card V)
    (s : LState G L) (hm : mass (small P ℓ s) ≤ 2 * tau V ℓ) :
    mass (bad P ℓ s) ≤ beta V ℓ / 16 := by
  let p y := ind (small P ℓ s y)
  let n := (Fintype.card V:ℝ)
  let c := exp ℓ/n * ∑ y, p y
  let D v := (∑ y ∈ A.nb v, p y) - c
  have hp := H.pos
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  have ha : c ≤ exp ℓ / (4*ℓ^3) := average H.min hn' hm
  have h1 (v : V) : ind (bad P ℓ s v) * (exp ℓ/(4*ℓ^3))^2 ≤ D v^2 := by
    by_cases he : bad P ℓ s v
    · rw [ind_pos he,one_mul]
      have hh : exp ℓ/(2*ℓ^3) ≤ ∑ y ∈ A.nb v, p y := by
        refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (h.1 v) (fun y _ _ => ind_nonneg _))
        simp only [p,ind,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
        exact le_of_lt he
      have hd : exp ℓ/(2*ℓ^3) = 2*(exp ℓ/(4*ℓ^3)) := by field_simp; norm_num
      exact pow_le_pow_left₀ (by positivity) (by unfold D; linarith only [hh,ha,hd]) _
    rw [ind_neg he, zero_mul]
    exact sq_nonneg _
  have h2 := (sum_le_sum (s:=univ) fun v _ => h1 v).trans (hb p)
  rw [← sum_mul] at h2
  have h3 : (∑ y, p y^2) = mass (small P ℓ s) := by
    refine sum_congr rfl fun y _ => ?_
    unfold p ind
    split_ifs <;> norm_num
  rw [h3] at h2
  apply le_of_mul_le_mul_right _ (show 0 < (exp ℓ/(4*ℓ^3))^2 by positivity)
  exact h2.trans ((mul_le_mul_of_nonneg_left hm (by positivity)).trans (rare H.min hn'.le))

end SparseS50
#print axioms SparseS50.sparse
