module
public import Count153

@[expose] public section

/-! Direct corollaries in the terminology of the merged manuscript at 344dcc27. The result for all smaller feasible palettes is separate in first153. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter Results110 EnsembleY50
variable {d q m n a b : ℕ}

open scoped PaperB.ComparedNumerals in
def isolation153 (d n : ℕ) (G : Network (Fin n)) : Prop :=
  ∀ q : ℕ, 2 ≤ q →
    |(d:ℝ)/q - (log d - 2*log (log d) + log 2)| ≤ 1/10 →
    let s := log q + (d:ℝ)/2*log (1-1/(q:ℝ)) + log (coverFraction d q)
    exp (-(log (d:ℝ))^2/10) ≤ s →
    0 < coverFraction d q ∧ Y115 q G ≠ 0 ∧
      |log (Y115 q G)/(n:ℝ) - s| < log (n:ℝ)/n

theorem vanishes153 : Tendsto (fun n : ℕ => log (n:ℝ)/n) atTop (nhds 0) := by
  have hz : Tendsto (fun x : ℝ => log x / x) atTop (nhds 0) := by
    simpa only [Real.rpow_one] using
      (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero
  exact hz.comp tendsto_natCast_atTop_atTop

theorem isolated153 (hd : 0 < d) (hl : 10^36 ≤ log (d:ℝ)) :
    likely137 d (isolation153 d) := by
  have ht : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply (slow153 hl ht).mono
  filter_upwards [(eventually_gt_atTop 0).filter_mono (evenSizes115.le d)] with n hn
  intro G hg q hq hb s hs
  have hu : Draw84.rate d q = s := rate135 hq
  obtain ⟨hne,hw⟩ := hg q ⟨hq,hb,hu.symm ▸ hs⟩
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  refine ⟨positive_in_band hd hq (by linarith) hb,hne,?_⟩
  rw [hu] at hw
  rw [show log (Y115 q G)/n-s = (log (Y115 q G)-n*s)/n by field_simp,
    abs_div,abs_of_pos hp]
  exact div_lt_div_of_pos_right hw hp

open scoped PaperB.ComparedNumerals in
def preciseTime153 (d n : ℕ) (G : Network (Fin n)) : Prop :=
  ∀ q, condition153 d q ∨ 2*d < q → ∀ η : ℝ, 0 < η → η ≤ 1/4 →
    ∃ k : ℕ, IsLeast {j | ∀ x : G.State (Fin q), half153 x j ≤ η} k ∧
      (n:ℝ)*log ((n:ℝ)/η)/(3*(d:ℝ)+2) ≤ k ∧ (k:ℝ) ≤ 2*tvTime139 d n η

theorem precise153 (hd : 16 ≤ d) (hl : 100 ≤ log (d:ℝ)) (hn : 2^18 ≤ n)
    {G : Network (Fin n)} (hf : fast151 0 1 n d G) :
    rapid153 d n G ∧ preciseTime153 d n G := by
  refine ⟨rapid_of153 (by omega) hl (by omega) hf.1.2.2.1.1.1,?_⟩
  intro q hq η he hu
  have H := hq.imp_left (Q_count (by omega : 0 < d) hl).mpr
  have htwo : 2 ≤ q := H.elim (fun h => h.1) fun _ => by omega
  have h := order_strong153 (by simpa using hn) (by omega) htwo (hf.2.1 q H) he hu
  have ht (j : ℕ) : tv151 G q η j ↔ ∀ x : G.State (Fin q), half153 x j ≤ η :=
    tv_iff153 (by simp; omega)
  simpa only [Fintype.card_fin,ht] using h

theorem main153 :
    (∀ᶠ d : ℕ in atTop, marginals152 d ∧ likely137 d (fun n G =>
       isolation153 d n G ∧ rapid153 d n G ∧ preciseTime153 d n G)) ∧
    (∃ D : ℕ, 16 ≤ D ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ,
      N ≤ n → ∀ d : ℕ, D ≤ d → Even (n*d) → (d:ℝ)^6*log d ≤ n →
      1-ε ≤ uniform d (rapid153 d n)) := by
  refine ⟨?_,rapid153_uniform⟩
  filter_upwards [conclusion152 (A:=0) (δ:=1) le_rfl zero_lt_one,
    eventually_ge_atTop 16,(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (10^36:ℝ))] with d hh hd hl
  change 10^36 ≤ log (d:ℝ) at hl
  obtain ⟨hm,a,b,_,_,_,_,h⟩ := hh
  refine ⟨hm,((isolated153 (by omega) hl).and (h 1 zero_lt_one).1).mono ?_⟩
  filter_upwards [(eventually_ge_atTop (2^18)).filter_mono (evenSizes115.le d)] with n hn
  exact fun _ hG => ⟨hG.1,precise153 hd (by linarith only [hl]) hn hG.2.2.1⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.vanishes153
#print axioms PaperB.Overlap107.isolated153
#print axioms PaperB.Overlap107.precise153
#print axioms PaperB.Overlap107.main153
