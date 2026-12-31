module
public import HighU50

@[expose] public section

/-! If the predicted count of modest lists is large and no
predicted colour class is excessive, every colour receives the
required long-list mass unless it has many short users. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Frame45 Independent44 Rare44 Redraw48
open Roots50 AtomBudget50 Incoming50 ObserveU50 HighU50 Column50
namespace TestU50
set_option maxHeartbeats 2200000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {x : V} {ℓ K R : ℝ}

def Data (R ℓ : ℝ) (x : V) (s : LState G L) :=
  ℓ^6 * mass (Long50.small R ℓ s) ≤ Fintype.card V ∧ Seen ℓ x s ∧ Few R ℓ s

variable (H : Frame G L ℓ K) (hR : 1 ≤ R) (hc : 2 * cap R ≤ ℓ)
    (h : Column50.Induced G A) (hb : Centred45.residual A (exp ℓ))
include H hR hc h hb

theorem usage (x : V) (s : LState G L) (hf : Few R ℓ s) (he : Enough R ℓ x s)
    (hl : ¬Large R ℓ x s) : Usage R ℓ s := by
  intro i
  by_contra! h'
  have hh := concentration H hR hc h.1 hb s i h'
  have hk := blockers H s i hf
  have h1 := sum_le_sum (s:=univ) fun v _ => LowerU50.point H.min hR hc (x:=x) v s i
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,← use_eq,← bulk_eq] at h1
  have hp := H.pos
  have h2 : (Fintype.card (Root G L x):ℝ) * (1/ℓ) ≤ ObserveU50.scale V ℓ :=
    (mul_le_mul_of_nonneg_right (ReachU50.card G L x)
      (by positivity : 0 ≤ (1:ℝ)/ℓ)).trans_eq (by unfold ObserveU50.scale; ring)
  have h3 : (∑ v : Root G L x, ind (high R ℓ s i v)) ≤ 900 * ObserveU50.scale V ℓ :=
    (ReachU50.sub G L x _ fun _ => ind_nonneg _).trans hh
  have h4 : (∑ v : Root G L x, ind (blocked R ℓ s i v)) ≤ ObserveU50.scale V ℓ :=
    (ReachU50.sub G L x _ fun _ => ind_nonneg _).trans hk
  have h5 : use R ℓ x s i < rate V ℓ := lt_of_not_ge fun h => hl ⟨i,h⟩
  have h6 : ℓ^23 * rate V ℓ = ObserveU50.scale V ℓ := by unfold rate ObserveU50.scale; field_simp
  have h7 : 0 ≤ ObserveU50.scale V ℓ := by unfold ObserveU50.scale; positivity
  unfold Enough at he
  linarith only [he,h1,h2,h3,h4,h6,h7,mul_le_mul_of_nonneg_left h5.le
    (show 0 ≤ ℓ^23 by positivity)]

lemma point (x : V) (s : LState G L) :
    ind (¬Budget R ℓ s) ≤ 2 * ind (¬Data R ℓ x s) +
      (ind (Seen ℓ x s) - ind (Enough R ℓ x s)) + ind (Large R ℓ x s) := by
  by_cases hd : Data R ℓ x s
  · rw [ind_neg (not_not.mpr hd),mul_zero,zero_add,ind_pos hd.2.1]
    by_cases hs : Enough R ℓ x s
    · rw [ind_pos hs,sub_self,zero_add]
      by_cases hl : Large R ℓ x s
      · rw [ind_pos hl]; exact (Copy50.indicator (fun t => ¬Budget R ℓ t) s).2
      have he : Budget R ℓ s := ⟨hd.1,usage H hR hc h hb x s hd.2.2 hs hl⟩
      rw [ind_neg (not_not.mpr he)]
      exact ind_nonneg _
    rw [ind_neg hs,sub_zero]
    exact ((Copy50.indicator (fun t => ¬Budget R ℓ t) s).2).trans
      (le_add_of_nonneg_right (ind_nonneg _))
  rw [ind_pos hd]
  have h1 : ind (Enough R ℓ x s) ≤ 1 := (Copy50.indicator (Enough R ℓ x) s).2
  have h2 : ind (¬Budget R ℓ s) ≤ 1 := (Copy50.indicator (fun t => ¬Budget R ℓ t) s).2
  linarith only [h1,h2,ind_nonneg (Seen ℓ x s),ind_nonneg (Large R ℓ x s)]

theorem split (x : V) (F : LState G L → ℝ) :
    part F (fun t => ¬Budget R ℓ t) ≤ 2 * part F (fun t => ¬Data R ℓ x t) +
      (part F (Seen ℓ x) - part F (Enough R ℓ x)) + part F (Large R ℓ x) := by
  have hp := sum_le_sum (s:=univ) fun s _ => mul_le_mul_of_nonneg_left
    (point H hR hc h hb x s) (sq_nonneg (F s))
  simp only [mul_add,mul_sub,mul_left_comm (F _^2) 2,sum_add_distrib,
    sum_sub_distrib,← mul_sum] at hp
  exact hp

end TestU50
#print axioms TestU50.usage
#print axioms TestU50.split
