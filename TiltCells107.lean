module
public import TiltCompare107
public import Reference107

@[expose] public section

/-! The reference entry on a compatible cell is close to its overlap entry
after scaling. Transfer the exceptional-cell bound to the overlap table. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ} {a b : Cell q}

private theorem single_cell (H : Balanced x) (b : Cell q) : cell x b ≤ 1/(q:ℝ) :=
  (single_le_sum (f:=x b.1) (fun j _ => H.nn b.1 j) (mem_univ b.2)).trans_eq (H.row b.1)

theorem ref_relative (H : Balanced x) (hq : (4:ℝ) ≤ q) (hc : compat a b) :
    |((q:ℝ)-1)*ref x a b - R x b.1 b.2| ≤ 2/(q:ℝ)*R x b.1 b.2 := by
  have hp : 0 < (q:ℝ) := by linarith
  have hu : (q:ℝ)*cell x a ≤ 1 :=
    (mul_le_mul_of_nonneg_left (single_cell H a) hp.le).trans_eq (mul_div_cancel₀ _ hp.ne')
  have h₂ : 2/(q:ℝ) ≤ 1/2 := by rw [div_le_iff₀ hp]; linarith
  have hm : 1/2 ≤ avail x a.1 a.2 := by
    rw [allowed H]
    linarith only [h₂,H.nn a.1 a.2]
  have hm' := positive H a.1 a.2
  have he : ((q:ℝ)-1)*ref x a b - R x b.1 b.2 =
      cell x b*(1-q*cell x a)/avail x a.1 a.2 := by
    rw [ref,ite_eq_left hc]
    change _ - (q:ℝ)*cell x b = _
    field_simp
    rw [allowed H]
    unfold cell
    field_simp
    ring
  have h₀ : 0 ≤ cell x b*(1-q*cell x a) :=
    mul_nonneg ((cell_law H).nn _) (sub_nonneg.mpr hu)
  have h₁ : cell x b*(1-q*cell x a) ≤ cell x b :=
    mul_le_of_le_one_right ((cell_law H).nn _)
      (sub_le_self 1 (mul_nonneg hp.le ((cell_law H).nn _)))
  have hR : 2/(q:ℝ)*R x b.1 b.2 = 2*cell x b := by
    change 2/(q:ℝ)*((q:ℝ)*cell x b) = _
    field_simp
  rw [he,abs_of_nonneg (div_nonneg h₀ hm'.le),div_le_iff₀ hm',hR]
  linarith only [h₁,mul_le_mul_of_nonneg_left hm ((cell_law H).nn b)]

theorem ref_scaled (H : Balanced x) (hq : (4:ℝ) ≤ q) (hc : compat a b) :
    ((q:ℝ)-1)*ref x a b ≤ 2 ∧
    |((q:ℝ)-1)*ref x a b - R x b.1 b.2| ≤ 2/(q:ℝ) := by
  have hp : 0 < (q:ℝ) := by linarith
  have hb : R x b.1 b.2 ≤ 1 :=
    (mul_le_mul_of_nonneg_left (single_cell H b) hp.le).trans_eq (mul_div_cancel₀ _ hp.ne')
  have h := (ref_relative H hq hc).trans (mul_le_of_le_one_right (by positivity) hb)
  have h₂ : 2/(q:ℝ) ≤ 1/2 := by rw [div_le_iff₀ hp]; linarith
  exact ⟨by linarith only [h₂,hb,(abs_le.mp h).2],h⟩

variable {P : Cell q → (Fin d → Cell q) → ℝ}

theorem Profile.tilt_count (D : Profile x P) (ha : 0 < cell x a)
    (E : Finset (Cell q)) (hq : (4:ℝ) ≤ q) {ε : ℝ} (hε : 4/(q:ℝ) ≤ ε)
    (hc : ∀ b ∈ E, compat a b)
    (ht : ∀ b ∈ E, ((q:ℝ)-1)*tilt (freq (P a)) (ref x a) b ≤ 2) :
    ((E.filter fun b => ε < |((q:ℝ)-1)*tilt (freq (P a)) (ref x a) b -
      R x b.1 b.2|).card:ℝ) ≤ 48*((q:ℝ)-1)*hell (freq (P a)) (ref x a)/ε^2 := by
  have hp : 0 < (q:ℝ) := by linarith
  have he : 0 < ε := lt_of_lt_of_le (by positivity) hε
  refine tilt_count_near (freq_law (D.law a ha) D.len) (ref_law D.bal a)
    (D.positive_ref ha) E (fun b => R x b.1 b.2) (by linarith) he ht
    (fun b hb => (ref_scaled D.bal hq (hc b hb)).1) (fun b hb => ?_)
  refine (ref_scaled D.bal hq (hc b hb)).2.trans ?_
  rw [show 4/(q:ℝ) = 2*(2/(q:ℝ)) by ring] at hε
  linarith only [hε]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.ref_relative
#print axioms PaperB.Overlap107.ref_scaled
#print axioms PaperB.Overlap107.Profile.tilt_count
