module
public import Identity135
public import Bridge135
public import Tail135

@[expose] public section

/-! Tight logarithmic error and exponential-scale concentration on the uniform simple graph. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter EnsembleY50
variable {d q : ℕ}


theorem log_count135 (hq : 2 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q) :
    ∀ η : ℝ, 0 < η → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in evenSizes115 d,
      EnsembleY50.uniform d (fun G : Network (Fin n) =>
        Y115 q G = 0 ∨ K ≤ |log (Y115 q G) - (n:ℝ)*Draw84.rate d q|) < η :=
  tight135 (band135 hq hl hb).1 hl hb hs ((scale_of_band (band135 hq hl hb).1 hl rfl rfl hb).upper135)

theorem umono135 {V : Type} [Fintype V] (d : ℕ) {P Q : Network V → Prop}
    (h : ∀ G, P G → Q G) : EnsembleY50.uniform d P ≤ EnsembleY50.uniform d Q := by
  unfold EnsembleY50.uniform
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (by positivity)
  intro G hG
  exact mem_filter.mpr ⟨(mem_filter.mp hG).1,h G (mem_filter.mp hG).2⟩

theorem concentration135 (hq : 2 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q) {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun n => EnsembleY50.uniform d (fun G : Network (Fin n) =>
      Y115 q G = 0 ∨ (n:ℝ)*γ ≤ |log (Y115 q G) - (n:ℝ)*Draw84.rate d q|))
      (evenSizes115 d) (nhds 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall
    fun _ => ha.trans_le (uniform_nn115 _ _),?_⟩
  intro η hη
  obtain ⟨K,_,hK⟩ := log_count135 hq hl hb hs η hη
  have hn : Tendsto (fun n : ℕ => (n:ℝ)*γ) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hγ
  filter_upwards [hK,(hn.eventually (eventually_ge_atTop K)).filter_mono
    (evenSizes115.le d)] with n he hh
  refine lt_of_le_of_lt ?_ he
  exact umono135 d fun _ h => h.imp_right (le_trans hh)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.umono135
#print axioms PaperB.Overlap107.log_count135
#print axioms PaperB.Overlap107.concentration135
