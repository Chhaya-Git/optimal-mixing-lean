module
public import Relative153
public import RealTime153

@[expose] public section

/-! The rapid part of the authors' merged main theorem. Test (Q) uses the actual fraction of surjective words and both accuracy conventions are explicit. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter Results110 EnsembleY50
variable {d q m n a b : ℕ}

open scoped PaperB.ComparedNumerals in
def condition153 (d q : ℕ) : Prop :=
  let ℓ := log (d:ℝ)
  let L := ℓ - 2*log ℓ + log 2
  let r := (d:ℝ)/q
  let p₀ := coverFraction d q
  let s := log q + (d:ℝ)/2*log (1-1/(q:ℝ)) + log p₀
  2 ≤ q ∧ q ≤ 2*d ∧
    (r ≤ L-1/10 ∨ (|r-L| ≤ 1/10 ∧ 0 < p₀ ∧ s ≤ -1/(q:ℝ)))

open scoped PaperB.ComparedNumerals in
def rapid153 (d n : ℕ) (G : Network (Fin n)) : Prop :=
  ∀ q, condition153 d q →
    feasible140 G q ∧ linked140 G q ∧ LS G d q ∧ ET G d q ∧
    ∀ η : ℝ, 0 < η → η ≤ 1/2 → ∀ k : ℕ,
      (time d n η ≤ k ∨ timeCoefficient d * n * log (n/η) ≤ k) →
      accuracy G q η k ∧ tv151 G q (η/2) k ∧ ∀ x : G.State (Fin q), half153 x k ≤ η/2

theorem rapid_of153 {G : Network (Fin n)} (hd : 0 < d) (hl : 100 ≤ log (d:ℝ))
    (hn : 0 < n) (h : mainSide d G) : rapid153 d n G := by
  intro q hq
  obtain ⟨he,hc,hs,ht,ha⟩ := h q ((Q_count hd hl).mpr hq)
  rw [Fintype.card_fin] at ha
  refine ⟨he,hc,hs,ht,?_⟩
  intro η hη hu k hk
  have hx := ha η hη hu k hk
  exact ⟨hx,relative_event153 (by simpa using hn) hx,relative153 hx⟩

theorem rapid153_finite : ∃ D : ℕ, 16 ≤ D ∧ ∀ d : ℕ, D ≤ d →
    ∀ n : ℕ, Even (n*d) → (d:ℝ)^6*log d ≤ n →
    1 - 10^113*(d:ℝ)^6/n ≤ uniform d (rapid153 d n) := by
  obtain ⟨D,hD,h⟩ := finite_ii.{0}
  obtain ⟨E,hE⟩ := eventually_atTop.mp
    ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (100:ℝ)))
  refine ⟨max D E,hD.trans (le_max_left _ _),?_⟩
  intro d hd n he hn
  obtain ⟨hd₁,hd₂⟩ := max_le_iff.mp hd
  have hl : 100 ≤ log (d:ℝ) := hE d hd₂
  have hp : 0 < d := by omega
  have hn' : 0 < n := Nat.cast_pos.mp
    (lt_of_lt_of_le (mul_pos (by positivity) (by linarith only [hl])) hn)
  have ht := h d hd₁ (Fin n) (by simpa) (by simpa)
  rw [Fintype.card_fin] at ht
  exact ht.trans (umono135 d (fun _ => rapid_of153 hp hl hn'))

theorem rapid153_uniform :
    ∃ D : ℕ, 16 ≤ D ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ,
      N ≤ n → ∀ d : ℕ, D ≤ d → Even (n*d) → (d:ℝ)^6*log d ≤ n →
      1-ε ≤ uniform d (rapid153 d n) := by
  apply uniform_reg147 (A:=0) (δ:=1) le_rfl zero_lt_one (fun n d => rapid153 d n)
  filter_upwards [eventually_gt_atTop 0,(tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (100:ℝ))] with d hd hl
  exact fun _ hn _ _ _ _ hg => rapid_of153 hd hl hn hg.2.1.1

end PaperB.Overlap107
#print axioms PaperB.Overlap107.rapid_of153
#print axioms PaperB.Overlap107.rapid153_finite
#print axioms PaperB.Overlap107.rapid153_uniform
