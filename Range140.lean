module
public import Ends140
public import Cutoff140

@[expose] public section

/-! The transition on the graph and the precise input required for smaller feasible palettes. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Results110 Filter
variable {d a b q : ℕ}

def smallPalette140 (d q : ℕ) : Prop :=
  2 ≤ q ∧ (q:ℝ) ≤ d / (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2 + 1/10)

def below140 (d n : ℕ) (G : Network (Fin n)) : Prop :=
  ∀ q, smallPalette140 d q → feasible140 G q → components140 G q

def full140 (d a b n : ℕ) (G : Network (Fin n)) : Prop :=
  feasible140 G a ∧ (∀ q ≤ a, feasible140 G q → components140 G q) ∧
  (∀ q ≥ b, mixes139 G d q) ∧
  ∃ c : ℕ, (c = a+1 ∨ c = b) ∧ feasible140 G c ∧
    ∀ q, feasible140 G q → (linked140 G q ↔ c ≤ q)

def local140 (d a b n : ℕ) (G : Network (Fin n)) : Prop :=
  feasible140 G a ∧
  (∀ q ≤ a, band140 d q → components140 G q) ∧
  (∀ q ≥ b, mixes139 G d q)

theorem alternatives140 (hl : 10^36 ≤ log (d:ℝ)) (ha : positive137 d a)
    (hq : 2 ≤ q) (hqa : q ≤ a) : band140 d q ∨ smallPalette140 d q := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have he := div_le_div_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) d) hp (Nat.cast_le.mpr hqa)
  let L := log (d:ℝ) - 2*log (log (d:ℝ)) + log 2
  by_cases hx : (d:ℝ)/q ≤ L+1/10
  · left
    refine ⟨hq,abs_le.mpr ⟨by linarith only [he,(abs_le.mp ha.2.1).1],?_⟩⟩
    unfold L at hx
    linarith only [hx]
  have hb := (band_rate108 (r:=L) hl (by unfold L; rw [sub_self,abs_zero]; norm_num)).1
  have hz : 0 < L+1/10 := by linarith only [hb,hl]
  exact Or.inr ⟨hq,(le_div_iff₀ hz).mpr ((le_div_iff₀' hp).mp (le_of_not_ge hx))⟩

theorem local_to_full140 {n : ℕ} [Nonempty (Fin n)] {G : Network (Fin n)}
    (hl : 10^36 ≤ log (d:ℝ)) (hr : ∀ x, (G.nb x).card = d)
    (e : endpoints140 d a b) (h : local140 d a b n G) (hb : below140 d n G) :
    full140 d a b n G := by
  have hd : 0 < d := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,Nat.cast_zero,log_zero] at hl
    norm_num at hl
  have hlo (q : ℕ) (hle : q ≤ a) (hq : feasible140 G q) : components140 G q :=
    (alternatives140 hl e.lower.1 (feasible_two140 hr hd hq) hle).elim
      (h.2.1 q hle) (fun hs => hb q hs hq)
  exact ⟨h.1,hlo,h.2.2,cutoff140 hr hd e.gap h.1 hlo h.2.2⟩

theorem local_range140 :
    ∀ᶠ d : ℕ in atTop, ∀ a b, endpoints140 d a b → likely137 d (local140 d a b) := by
  filter_upwards [common_event139] with d h
  intro a b e
  apply (h 1 zero_lt_one).mono
  refine Eventually.of_forall fun n G hG => ?_
  have h₁ := hG.2.1
  refine ⟨(isolated_components140 (h₁ a e.lower.1)).2,?_,?_⟩
  · exact fun q hqa hq => (isolated_components140 (h₁ q (e.pos q hq hqa))).1
  exact fun q hq => hG.2.2 q ((le_or_gt q (2*d)).imp_left (e.rapid q hq))

theorem sufficient140 (hl : 10^36 ≤ log (d:ℝ)) (e : endpoints140 d a b)
    (h : likely137 d (local140 d a b)) (hjs : likely137 d (below140 d)) :
    likely137 d (full140 d a b) := by
  apply (h.and hjs).regular
  intro n hn G hr hG
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  exact local_to_full140 hl hr e hG.1 hG.2

end PaperB.Overlap107
#print axioms PaperB.Overlap107.alternatives140
#print axioms PaperB.Overlap107.local_to_full140
#print axioms PaperB.Overlap107.local_range140
#print axioms PaperB.Overlap107.sufficient140
