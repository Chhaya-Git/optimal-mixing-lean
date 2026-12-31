module
public import CrossLog107
public import Positive84

@[expose] public section

/-! Average the splitting estimate with the actual source type mass. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

open PaperB.Draw84 (p)
def hbar (x : Fin q → Fin q → ℝ) (P : Cell q → (Fin d → Cell q) → ℝ) :=
  ∑ a, cell x a * hell (freq (P a)) (ref x a)

def pairHit (x : Fin q → Fin q → ℝ) (P : Cell q → (Fin d → Cell q) → ℝ) (a : Cell q) :=
  chance (d:=d) (valid a) (tilt (freq (P a)) (ref x a))

def correction (x : Fin q → Fin q → ℝ) (P : Cell q → (Fin d → Cell q) → ℝ) :=
  ∑ a, cell x a * log (pairHit x P a / (p d (q-1))^2)

def phi (x : Fin q → Fin q → ℝ) (P : Cell q → (Fin d → Cell q) → ℝ) :=
  entropy (cell x) + (∑ a, cell x a * entropy (P a)) - (d:ℝ)/2*entropy (edgeLaw x P)

variable (D : Profile x P)
include D

theorem Profile.hbar_nonneg : 0 ≤ hbar x P :=
  sum_nonneg fun a _ => mul_nonneg ((cell_law D.bal).nn a)
    (sum_nonneg fun _ _ => sq_nonneg _)

theorem Profile.hit_pos (a : Cell q) (ha : 0 < cell x a) : 0 < pairHit x P a :=
  (split_word D.len (D.law a ha) (D.support a ha) (ref_law D.bal a) (D.positive_ref ha)).1

theorem Profile.split_sum :
    (∑ a, cell x a * entropy (P a)) -
      (d:ℝ)/2 * (∑ a, cell x a * entropy (freq (P a))) ≤
      (∑ a, cell x a * log (pairHit x P a)) - (d:ℝ)/2 * crossLog x P - (d:ℝ)/2 * hbar x P := by
  unfold crossLog hbar
  rw [mul_sum _ _ (d/2:ℝ),mul_sum _ _ (d/2:ℝ),mul_sum _ _ (d/2:ℝ)]
  simp only [←sum_sub_distrib]
  refine sum_le_sum fun a _ => ?_
  rcases ((cell_law D.bal).nn a).eq_or_lt with ha|ha
  · simp [←ha]
  have hs := (split_word D.len (D.law a ha) (D.support a ha)
    (ref_law D.bal a) (D.positive_ref ha)).2
  unfold pairHit
  linarith only [mul_le_mul_of_nonneg_left hs ha.le]

theorem Profile.available (a : Cell q) (ha : 0 < cell x a) : q-1 ≤ d := by
  obtain ⟨z,hz⟩ := (D.law a ha).some_pos
  have he := (D.support a ha z hz).2.1
  have hsub : univ.erase a.1 ⊆ univ.image (fun i => (z i).1) := by
    intro k hk
    obtain ⟨i,hi⟩ := he k (mem_erase.mp hk).1
    exact mem_image.mpr ⟨i,mem_univ _,hi⟩
  simpa only [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] using
    (card_le_card hsub).trans card_image_le

theorem Profile.p_pos : 0 < p d (q-1) := by
  obtain ⟨a,ha⟩ := (cell_law D.bal).some_pos
  have hq := D.bal.large
  exact Draw84.p_pos (by omega) (D.available a ha)

theorem Profile.correction_eq :
    correction x P = (∑ a, cell x a * log (pairHit x P a)) - 2*log (p d (q-1)) := by
  have h (a : Cell q) : cell x a * log (pairHit x P a / p d (q-1)^2) =
      cell x a * log (pairHit x P a) - 2*log (p d (q-1))*cell x a := by
    rcases ((cell_law D.bal).nn a).eq_or_lt with ha|ha
    · simp [←ha]
    rw [log_div (D.hit_pos a ha).ne' (pow_ne_zero _ D.p_pos.ne'),log_pow]
    push_cast
    ring
  unfold correction
  simp only [h,sum_sub_distrib,←mul_sum,(cell_law D.bal).total,mul_one]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Profile.split_sum
#print axioms PaperB.Overlap107.Profile.p_pos
#print axioms PaperB.Overlap107.Profile.correction_eq
