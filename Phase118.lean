module
public import Spare118
public import Experiment118
public import Peak118

@[expose] public section

/-! Character of an independent decoration. Equality in the triangle inequality forces a common outgoing phase at each centre. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C : Type} [Fintype C] {d : ℕ} {N : C → Finset C}
  {E : C → (Fin d → C) → Prop} {μ : marked118 C d → ℝ}
  {χ : C → C → ℂ}

def wordPhase118 (χ : C → C → ℂ) (p : marked118 C d) :=
  ∏ i, χ p.1 (p.2 i)

def char118 (μ : marked118 C d → ℝ) (χ : C → C → ℂ) :=
  ∑ p, (μ p:ℂ) * wordPhase118 χ p

omit [Fintype C] in
theorem phase_norm118 (hu : ∀ a b, ‖χ a b‖ = 1) (p : marked118 C d) :
    ‖wordPhase118 χ p‖ = 1 := by
  rw [wordPhase118,norm_prod]
  exact prod_eq_one (fun _ _ => hu _ _)

theorem phase_row118 (hs : spare118 d N E) (hm : Law μ)
    (hp : ∀ a z, E a z → 0 < μ (a,z)) (hu : ∀ a b, ‖χ a b‖ = 1)
    (he : ‖char118 μ χ‖ = 1) (a b c : C) (hb : b ∈ N a) (hc : c ∈ N a) :
    χ a b = χ a c := by
  obtain ⟨z,w,i,hz,hw,hb',hc',hj⟩ := hs a b c hb hc
  have h := peak118 hm (f:=wordPhase118 χ) (fun p _ => phase_norm118 hu p)
    he (a,z) (a,w) (hp _ _ hz) (hp _ _ hw)
  have htail : (∏ j ∈ univ.erase i, χ a (z j)) = ∏ j ∈ univ.erase i, χ a (w j) :=
    prod_congr rfl fun j h => by rw [hj j (mem_erase.mp h).1]
  have hne : (∏ j ∈ univ.erase i, χ a (w j)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ => norm_ne_zero_iff.mp ((hu _ _).trans_ne one_ne_zero)
  change (∏ j, χ a (z j)) = (∏ j, χ a (w j)) at h
  rw [←mul_prod_erase _ _ (mem_univ i),←mul_prod_erase _ (fun j => χ a (w j)) (mem_univ i),
    htail,hb',hc'] at h
  exact mul_right_cancel₀ hne h

end PaperB.Overlap107
#print axioms PaperB.Overlap107.phase_norm118
#print axioms PaperB.Overlap107.phase_row118
