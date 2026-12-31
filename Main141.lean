module
public import Main140
public import Uniform141
public import Bracket141
public import Margin141

@[expose] public section

/-! A common second-order location estimate for both integer endpoints and any unresolved palette. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Results110 Filter
variable {d a b q : ℕ}

def located141 (d q : ℕ) : Prop :=
  let ℓ := log (d:ℝ)
  let u := log ℓ/ℓ
  let L := ℓ-2*log ℓ+log 2
  |((d:ℝ)/q - L) - 2*u| ≤ 4000*u^2

theorem location141 (hl : 10^36 ≤ log (d:ℝ)) (e : endpoints140 d a b)
    (h₁ : a ≤ q) (h₂ : q ≤ b) : located141 d q := by
  unfold located141
  intro ℓ u L
  obtain ⟨p,hp,hp₁,hp₂⟩ := upper_round141 hl
  obtain ⟨m,hm,hm₁,hm₂⟩ := lower_round141 hl
  change 2*u+3999*u^2 ≤ (d:ℝ)/p-L at hp₁
  change (d:ℝ)/p-L ≤ 2*u+4000*u^2 at hp₂
  change 2*u-4000*u^2 ≤ (d:ℝ)/m-L at hm₁
  change (d:ℝ)/m-L ≤ 2*u-3999*u^2 at hm₂
  have sp := small_shift141 hl (x:=(d:ℝ)/p-L)
    (abs_le.mpr ⟨by linarith only [hp₁,sq_nonneg u], by linarith only [hp₂]⟩)
  have sm := small_shift141 hl (x:=(d:ℝ)/m-L)
    (abs_le.mpr ⟨by linarith only [hm₁], by linarith only [hm₂,sq_nonneg u]⟩)
  have rp : (d:ℝ)/p = L + ((d:ℝ)/p - L) := by ring
  have rm : (d:ℝ)/m = L + ((d:ℝ)/m - L) := by ring
  have hpos := plus141 hp hl rp sp.2 (narrow141 hp hl rp sp.1) hp₁
  have hneg := minus141 hm hl rm sm.2 (narrow141 hm hl rm sm.1) hm₂
  have hpq := (e.lower.2 hpos).trans h₁
  have hqm := h₂.trans (e.upper.2 hneg)
  have hi := div_le_div_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) d)
    (Nat.cast_pos.mpr (by omega : 0<p)) (Nat.cast_le.mpr hpq)
  have lo := div_le_div_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) d)
    (Nat.cast_pos.mpr (by omega : 0<q)) (Nat.cast_le.mpr hqm)
  exact abs_le.mpr ⟨by linarith only [lo,hm₁], by linarith only [hi,hp₂]⟩

theorem endpoints141 :
    ∀ᶠ d : ℕ in atTop, ∃ a b, endpoints140 d a b ∧
      (¬exceptional140 d → a+1=b) ∧
      (∀ q, a ≤ q → q ≤ b → located141 d q) ∧ likely137 d (local140 d a b) := by
  filter_upwards [band_range140,(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (10^36:ℝ))] with d hd hl
  obtain ⟨a,b,e,he,_,h⟩ := hd
  exact ⟨a,b,e,he,fun _ => location141 hl e,h⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.location141
#print axioms PaperB.Overlap107.endpoints141
