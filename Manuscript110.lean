module
public import Statements110

@[expose] public section

/-! Explicit constants and both time formulations for the uniform
single-site heat bath. A single event works for all admitted palettes. -/
noncomputable section
open scoped Classical
namespace PaperB.Results110
open Finset Real Redraw93
set_option maxHeartbeats 2200000
variable {V : Type*} [Fintype V] {G : Network V} {q d n : ℕ}

def accuracy (G : Network V) (q : ℕ) (η : ℝ) (t : ℕ) :=
  ∀ x y : G.State (Fin q),
    |G.heat^[t] (fun i => @ite ℝ (y = i) (Classical.propDecidable _) 1 0) x /
      G.uniform y - 1| ≤ η

def time (d n : ℕ) (η : ℝ) : ℝ :=
  (10 : ℝ) ^ (14 : ℕ) * (n : ℝ) *
    ((d : ℝ) ^ (3 : ℕ) * (Real.log (d : ℝ)) ^ (11 : ℕ) * Real.log (n : ℝ) + Real.log (1 / η))

def timeCoefficient (d : ℕ) : ℝ :=
  (10 : ℝ) ^ (14 : ℕ) * (d : ℝ) ^ (3 : ℕ) * (Real.log (d : ℝ)) ^ (11 : ℕ)

theorem coarse_time {η : ℝ} (hd : 16 ≤ d) (hn : 0 < n) (he : 0 < η) (hu : η ≤ 1/2) :
    time d n η ≤ timeCoefficient d * n * log (n/η) := by
  have hd' : (16:ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < (d:ℝ) := by linarith
  have hv : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hl : 1 ≤ log (d:ℝ) := (le_log_iff_exp_le hp).mpr (by linarith only [hd',exp_one_lt_d9])
  have hη : 0 ≤ -log η := neg_nonneg.mpr (log_nonpos he.le (by linarith only [hu]))
  have hw : 1 ≤ (d:ℝ)^3*(log d)^11 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith only [hd'])) (one_le_pow₀ hl)
  have hk := mul_le_mul_of_nonneg_right hw (mul_nonneg hv.le hη)
  rw [time,timeCoefficient,log_div hv.ne' he.ne',log_div (by norm_num) he.ne',log_one]
  linarith only [hk]

def mainSide (d : ℕ) (G : Network V) : Prop :=
  ∀ q, Q d q → Nonempty (G.State (Fin q)) ∧
    (∀ x y : G.State (Fin q), Relation.ReflTransGen (G.move univ) x y) ∧
    LS G d q ∧ ET G d q ∧
    ∀ η : ℝ, 0 < η → η ≤ 1/2 → ∀ t : ℕ,
      (time d (Fintype.card V) η ≤ t ∨
       timeCoefficient d * Fintype.card V * log (Fintype.card V/η) ≤ t) →
      accuracy G q η t

theorem of_rapid (hd : 16 ≤ d) (hn : 0 < Fintype.card V)
    (hg : rapid106 d G) : mainSide d G := by
  intro q hq
  have hq' := test_iff.mp hq
  let _ : Nonempty (Fin q) := ⟨⟨0,by have h := hq'.1; omega⟩⟩
  obtain ⟨he,hc⟩ := hg.1.2.1 q hq'
  obtain ⟨hf,_,hm⟩ := hg.2 q hq'
  obtain ⟨hl,ht⟩ := both hf
  refine ⟨he,hc,hl,ht,?_⟩
  intro η hp hu t hw
  have hy : η ≤ 1 := by linarith only [hu]
  apply hm η hp hy t
  have h := hw.elim id (fun w => (coarse_time hd hn hp hu).trans w)
  have hη : 0 ≤ log (1/η) := log_nonneg ((one_le_div hp).mpr hy)
  unfold time at h
  linarith only [h,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card V)) hη]

theorem main_ii : ∃ d₀ : ℕ, 16 ≤ d₀ ∧
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (V : Type*) [Fintype V],
    N ≤ Fintype.card V → ∀ d : ℕ, d₀ ≤ d → Even (Fintype.card V*d) →
    (d:ℝ)^6*log d ≤ Fintype.card V →
    1-ε ≤ EnsembleY50.uniform d (fun G : Network V => mainSide d G) := by
  obtain ⟨d₀,h₀,hr⟩ := palette_uniform106
  refine ⟨d₀,h₀,?_⟩
  intro ε he
  obtain ⟨N,hN⟩ := hr ε he
  refine ⟨max 1 N,?_⟩
  intro V _ hn d hd hm hs
  obtain ⟨hv,hv'⟩ := max_le_iff.mp hn
  refine (hN V hv' d hd hm hs).trans ?_
  unfold EnsembleY50.uniform
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (Nat.cast_nonneg _)
  intro G hG
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hG
  exact mem_filter.mpr ⟨h₁,of_rapid (h₀.trans hd) hv h₂⟩

end PaperB.Results110
#print axioms PaperB.Results110.coarse_time
#print axioms PaperB.Results110.of_rapid
#print axioms PaperB.Results110.main_ii

