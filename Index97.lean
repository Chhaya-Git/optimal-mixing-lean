module
public import Palette97

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real Penalty87

/-- The four bounds needed on an active palette. -/
def Eligible97 (d ℓ B : ℝ) (p : ℕ) : Prop :=
  0 < p ∧ ℓ/2 ≤ d/p ∧ d/p ≤ 2*ℓ ∧ d/p ≤ ℓ-2*log ℓ+B

theorem eligible97 {d q j : ℕ} {C₀ t : ℝ}
    (hd : 1 < d) (hl : 10^36 ≤ log (d:ℝ))
    (hc : 4*C₀ ≤ log (log d)) (hc' : 0 ≤ C₀)
    (hq : Penalty87.eligible d (log d) q) (hj : j < deletionLimit q)
    (ht : 1-C₀/log d ≤ t) (ht' : t ≤ 1-(j:ℝ)/deletionLimit q) :
    Eligible97 d (log d) (2+4*C₀) (q-j) :=
  palette97 hd hl hc hc' hq hj ht ht'

theorem Eligible97.le_degree {d p : ℕ} {B : ℝ}
    (h : Eligible97 d (log d) B p) (hl : 10^36 ≤ log (d:ℝ)) : p ≤ d := by
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr h.1
  exact Nat.cast_le.mp ((one_le_div hp).mp
    ((show 1 ≤ log (d:ℝ)/2 by linarith only [hl]).trans h.2.1))

def index97 (d : ℕ) {B : ℝ} (P : Ladder96 (log d) B) :=
  ((range (d+1)).filter (Eligible97 d (log d) B)) ×ˢ range (P.N+1)

theorem mem_index97 {d : ℕ} {B : ℝ} {P : Ladder96 (log d) B} {i : ℕ × ℕ}
    (hl : 10^36 ≤ log (d:ℝ)) :
    i ∈ index97 d P ↔ Eligible97 d (log d) B i.1 ∧ i.2 ≤ P.N := by
  simp only [index97, mem_product, mem_filter, mem_range, Nat.lt_succ_iff]
  exact ⟨fun h => ⟨h.1.2,h.2⟩, fun h => ⟨⟨h.1.le_degree hl,h.1⟩,h.2⟩⟩

/-- Even the full product of the palette and level ranges fits the
number of tests permitted by the simultaneous graph event. -/
theorem index97_card {n d : ℕ} {B : ℝ} (P : Ladder96 (log d) B)
    (hd : 1 < d) (hn : (d:ℝ)^6*log d ≤ n) : (index97 d P).card ≤ n := by
  have hd₂ : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hd₁ : (1:ℝ) ≤ d := by linarith
  have hd₆ : (d:ℝ)+1 ≤ (d:ℝ)^6 := by
    apply le_trans _ (pow_le_pow_right₀ hd₁ (by decide : 2 ≤ 6))
    nlinarith only [hd₂]
  rw [index97, card_product]
  apply le_trans (Nat.mul_le_mul_right _ (card_filter_le _ _))
  rw [card_range, card_range]
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_one]
  exact (mul_le_mul hd₆ P.count (by positivity) (by positivity)).trans hn

/-- The graph event is uniform over every eligible palette and grid level. -/
def Good97 {V : Type*} [Fintype V] (d : ℕ) (C₀ : ℝ)
    (P : Ladder96 (log d) (2+4*C₀)) (G : Network V) : Prop :=
  (graphReady d C₀ choiceB G ∧ ObserveU50.Classes G (log d)) ∧
  (Centred45.residual G d ∧ ∀ p : ℕ, Eligible97 d (log d) (2+4*C₀) p →
    ∀ j ≤ P.N, Masked96.Controlled G (Fin p) ⌈c₃ choiceB*log d⌉₊
      ((Fintype.card V:ℝ)/200) (P.a j/2) (2*P.level j))

end PaperB.Redraw93
#print axioms PaperB.Redraw93.eligible97
#print axioms PaperB.Redraw93.Eligible97.le_degree
#print axioms PaperB.Redraw93.mem_index97
#print axioms PaperB.Redraw93.index97_card
