module
public import Tight135
public import First135

@[expose] public section

/-! The isolation count in the main theorem, with all probabilistic and spectral inputs discharged. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter EnsembleY50
variable {d q : ℕ}


theorem complement135 {V : Type} [Fintype V] (d : ℕ) (P : Network V → Prop)
    (h : (ensemble V d).card ≠ 0) :
    EnsembleY50.uniform d (fun g => ¬ P g) = 1 - EnsembleY50.uniform d P := by
  apply eq_sub_iff_add_eq.mpr
  unfold EnsembleY50.uniform
  rw [←add_div,←Nat.cast_add,add_comm,card_filter_add_card_filter_not,div_self (by exact_mod_cast h)]

theorem main_i135 (hq : 2 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q) {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun n => EnsembleY50.uniform d (fun G : Network (Fin n) =>
      Y115 q G ≠ 0 ∧ |log (Y115 q G) - (n:ℝ)*Draw84.rate d q| < (n:ℝ)*γ))
      (evenSizes115 d) (nhds 1) := by
  have ht := (tendsto_const_nhds (x := (1:ℝ))).sub (concentration135 hq hl hb hs hγ)
  rw [sub_zero] at ht
  apply ht.congr'
  obtain ⟨a,p,b,B,_,hp,_,_,h⟩ := simple_count124 (band135 hq hl hb).1 hl hb hs
  filter_upwards [h] with n hn
  have hne : (ensemble (Fin n) d).card ≠ 0 := by
    intro he
    have h' := hp.trans_le hn.1
    simp only [EnsembleY50.uniform,he,Nat.cast_zero,div_zero,lt_self_iff_false] at h'
  simp only [←complement135 d _ hne,not_or,not_le,ne_eq]

theorem eventually135 :
    ∀ᶠ d : ℕ in atTop, ∀ q : ℕ, 2 ≤ q →
      |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10 →
      exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q → ∀ γ : ℝ, 0 < γ →
        Tendsto (fun n => EnsembleY50.uniform d (fun G : Network (Fin n) =>
          Y115 q G ≠ 0 ∧ |log (Y115 q G) - (n:ℝ)*Draw84.rate d q| < (n:ℝ)*γ))
          (evenSizes115 d) (nhds 1) := by
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (10^36:ℝ))] with d hd
  exact fun _ hq hb hs _ hγ => main_i135 hq hd hb hs hγ

end PaperB.Overlap107
#print axioms PaperB.Overlap107.complement135
#print axioms PaperB.Overlap107.main_i135
#print axioms PaperB.Overlap107.eventually135
