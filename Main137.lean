module
public import Events137
public import GraphOrbit115

@[expose] public section

/-! Both sides on the same graph, simultaneously over palettes for each fixed sufficiently large degree. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter Results110

open scoped PaperB.ComparedNumerals in
def positive137 (d q : ℕ) : Prop :=
  2 ≤ q ∧ |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10 ∧
    exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q

def isolated137 (d q : ℕ) (γ : ℝ) (n : ℕ) (G : Network (Fin n)) : Prop :=
  Y115 q G ≠ 0 ∧ |log (Y115 q G) - (n:ℝ)*Draw84.rate d q| < (n:ℝ)*γ ∧
  (¬ ∀ s t : G.State (Fin q), Relation.ReflTransGen (G.move univ) s t) ∧
  ∃ S : Finset (G.State (Fin q)), S.card = q.factorial ∧
    ∀ s ∈ S, frozen115 G s.val ∧ ∀ t, Relation.ReflTransGen (G.move univ) s t → t = s

theorem positive_side137 {d q : ℕ} {γ : ℝ} (hl : 10^36 ≤ log (d:ℝ))
    (h : positive137 d q) (hγ : 0 < γ) : likely137 d (isolated137 d q γ) := by
  obtain ⟨hq,hb,hs⟩ := h
  apply likely137.mono (main_i135 hq hl hb hs hγ)
  filter_upwards [(eventually_ge_atTop 1).filter_mono (evenSizes115.le d)] with n hn
  intro G hG
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hc : ∃ c : Fin n → Fin q, frozen115 G c := by
    by_contra! h
    apply hG.1
    rw [Y115,Nat.cast_eq_zero,card_eq_zero,eq_empty_iff_forall_notMem]
    exact fun c hc => h c (mem_filter.mp hc).2
  obtain ⟨c,hf⟩ := hc
  exact ⟨hG.1,hG.2,hf.disconnected hq,hf.components⟩

theorem rapid_side137 :
    ∀ᶠ d : ℕ in atTop, likely137 d (fun _ G => mainSide d G) := by
  obtain ⟨d₀,_,h⟩ := finite_ii
  filter_upwards [eventually_ge_atTop d₀] with d hd
  have ht := (tendsto_const_nhds (x:=(1:ℝ))).sub
    ((tendsto_const_div_atTop_nhds_zero_nat (10^113*(d:ℝ)^6)).mono_left (evenSizes115.le d))
  rw [sub_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds _
    (Eventually.of_forall fun n => unit137 d _)
  filter_upwards [even_eventually125 d,(tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((d:ℝ)^6*log d))).filter_mono (evenSizes115.le d)] with n hn hs
  simpa only [Fintype.card_fin] using h d hd (Fin n) (by simpa using hn) (by simpa using hs)

theorem simultaneous137 :
    ∀ᶠ d : ℕ in atTop, ∀ γ : ℝ, 0 < γ →
      likely137 d (fun n G => mainSide d G ∧ ∀ q : ℕ, positive137 d q → isolated137 d q γ n G) := by
  filter_upwards [rapid_side137,(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (10^36:ℝ))] with d ha hl
  intro γ hγ
  let S := (range (d+1)).filter (positive137 d)
  apply (ha.all S (fun q => isolated137 d q γ) (fun _ hq =>
    positive_side137 hl (mem_filter.mp hq).2 hγ)).mono
  refine Eventually.of_forall fun _ _ h => ⟨h.1,fun q hq => h.2 q (mem_filter.mpr ⟨?_,hq⟩)⟩
  exact mem_range.mpr (Nat.lt_succ_of_le (band135 hq.1 hl hq.2.1).2)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.positive_side137
#print axioms PaperB.Overlap107.rapid_side137
#print axioms PaperB.Overlap107.simultaneous137
