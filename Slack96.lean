module
public import Finish96
public import Main95

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Rare44 Real Penalty87
variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    {s t : V → C} {G : Network V} {blank : C} {A : V → Finset C}
    {Z S : Finset V} {m u : ℝ} {x : V}

variable {d ℓ B H H' v : ℝ}

open Tables92
theorem palette96 {d q j : ℕ} {C₀ t : ℝ}
    (hl : 10^36 ≤ log (d:ℝ)) (hc : 4*C₀ ≤ log (log d)) (hc' : 0 ≤ C₀)
    (hb : inBand d q) (hj : j < deletionLimit q)
    (ht : 1-C₀/log d ≤ t) (ht' : t ≤ 1-(j:ℝ)/deletionLimit q) :
    0 < ((q-j:ℕ):ℝ) ∧
    (d:ℝ)/((q-j:ℕ):ℝ) ≤ log d-2*log (log d)+(2+4*C₀) ∧
    2+4*C₀ ≤ log (d:ℝ) := by
  let l := log (d:ℝ)
  have hl₀ : 0 < l := by unfold l; linarith only [hl]
  have h₁ : 2+4*C₀ ≤ l := by
    have hlog := log_le_sub_one_of_pos (show 0 < l/4 by positivity)
    rw [log_div hl₀.ne' (by norm_num)] at hlog
    unfold l at *
    linarith only [hl,hc,hlog,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  have hjq : deletionLimit q ≤ q := by unfold deletionLimit; omega
  have hp : 0 < ((q-j:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have hq : (0:ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hJ : (0:ℝ) < deletionLimit q := Nat.cast_pos.mpr (by omega)
  refine ⟨hp,?_,h₁⟩
  have hb' := (abs_le.mp hb.2).2
  have hl₂ : (d:ℝ)/q ≤ l-2*log l+2 := by
    unfold l
    linarith only [hb',log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hload : (d:ℝ)/q ≤ 2*l := by
    have h2 : 2 ≤ l := by unfold l; linarith only [hl]
    linarith only [hl₂,h2,log_nonneg (by linarith only [h2] : 1 ≤ l)]
  have hrate : (j:ℝ)/q ≤ C₀/l :=
    (div_le_div_of_nonneg_left (Nat.cast_nonneg j) hJ (Nat.cast_le.mpr hjq)).trans
      (by unfold l; linarith only [ht,ht'])
  have hj₂ : (j:ℝ) ≤ (q:ℝ)/2 := by
    have ht₂ := hrate.trans ((div_le_iff₀ hl₀).mpr (by linarith only [h₁,hc'] : C₀ ≤ 1/2*l))
    linarith only [(div_le_iff₀ hq).mp ht₂]
  have heq : ((q-j:ℕ):ℝ) = (q:ℝ)-j := Nat.cast_sub (by omega)
  have hdiv : (j:ℝ)/((q-j:ℕ):ℝ) ≤ 2*(C₀/l) := by
    refine (div_le_div_of_nonneg_left (Nat.cast_nonneg j) (by positivity : 0 < (q:ℝ)/2)
      (by linarith only [hj₂,heq])).trans ?_
    rw [show (j:ℝ)/((q:ℝ)/2) = 2*((j:ℝ)/q) by ring]
    exact mul_le_mul_of_nonneg_left hrate (by norm_num)
  have hpart := mul_le_mul hload hdiv (by positivity) (by positivity)
  rw [show 2*l*(2*(C₀/l)) = 4*C₀ by field_simp; ring] at hpart
  have he : (d:ℝ)/((q-j:ℕ):ℝ) = (d:ℝ)/q+(d:ℝ)/q*((j:ℝ)/((q-j:ℕ):ℝ)) := by
    field_simp
    rw [heq]
    ring
  change (d:ℝ)/((q-j:ℕ):ℝ) ≤ l-2*log l+(2+4*C₀)
  linarith only [he,hl₂,hpart]

end PaperB.Redraw93
#print axioms PaperB.Redraw93.palette96
