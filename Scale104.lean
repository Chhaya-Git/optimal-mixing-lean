module
public import Main103
public import Cover104

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real Rare44 Independent44 Penalty87 Clear97
set_option maxHeartbeats 1500000
variable {V C : Type*} [Fintype V] {G : Network V} {d q h m : ℕ}
    {ℓ r K : ℝ} {W Y Z : Finset V} {x : V}

open Flags.Secant.Adaptive AtomBudget50 EnsembleY50
variable {U : Finset V} {n N : ℕ}

open Scale71 Explicit72

def cap104 (K : ℝ) := ChooseH50.cap K radius101_wide
def scale104 (K : ℝ) : ℝ := 10^24+2*radius101_wide+cap104 K

theorem cap_ge104 (hK : 1 ≤ K) : 1 ≤ cap104 K := by
  have h := (ChooseH50.size hK radius_ge101_wide).2
  unfold cap104
  linarith only [h]

theorem giant104 (hK : 1 ≤ K) (hl : 10^36 ≤ ℓ) (hj : (scale104 K)^100 ≤ log ℓ) :
    Giant (scale104 K) ℓ :=
  ⟨by unfold scale104; linarith only [radius_ge101_wide,cap_ge104 hK],hj,hj.trans
    (by linarith only [Real.log_le_sub_one_of_pos (show 0 < ℓ by linarith only [hl])])⟩

def missing104 (G : Network V) (K ℓ : ℝ) :=
  Mean69.Miss G (exp ℓ) (1/(ℓ/scale104 K)) (Explicit72.level ℓ (scale104 K))
    (2*Fintype.card V*unitCost (Explicit72.level ℓ (scale104 K)) (1/(ℓ/scale104 K)))

/-- The moment estimate needs no hypothesis on d/q. -/
theorem missing_prob104 (H : ScopeH50.Data (Fintype.card V) d ℓ) (g : Giant (scale104 K) ℓ) :
    uniform d (fun G : Network V => CutsC50.Lower G ℓ 1024 ∧ ¬missing104 G K ℓ) ≤
      exp (-ScopeH50.size (Fintype.card V) d ℓ) := by
  let _ : Nonempty V := Fintype.card_pos_iff.mp (Nat.cast_pos.mp H.hn)
  have sh : Shape (Fintype.card V) d ℓ (1/(ℓ/scale104 K)) (Explicit72.level ℓ (scale104 K)) := by
    have hl := g.pos
    have ha := g.apos
    rw [show 1/(ℓ/scale104 K)=scale104 K/ℓ by field_simp]
    refine ⟨H,g.width.1,g.width.2,g.lo,g.hi,?_⟩
    rw [← H.log]; exact g.lower
  exact (Moment70.estimate sh.test).trans sh.control

/-- Charge up to n/d prescriptions in the scalar estimate. Actual
prescriptions are smaller by a factor of 2ℓ¹⁰. -/
theorem board104 (H : ScopeH50.Data n d ℓ) (hn : (d:ℝ)^6 ≤ n) (g : Giant (scale104 K) ℓ) :
    Board (scale104 K) ℓ (exp ℓ) n (n/exp ℓ) :=
  ⟨g,by rw [H.log]; exact H.large,by rw [H.log]; exact hn,by rw [mul_div_cancel₀ _ (exp_pos _).ne']⟩

end PaperB.Redraw93
#print axioms PaperB.Redraw93.cap_ge104
#print axioms PaperB.Redraw93.giant104
#print axioms PaperB.Redraw93.missing_prob104
#print axioms PaperB.Redraw93.board104
