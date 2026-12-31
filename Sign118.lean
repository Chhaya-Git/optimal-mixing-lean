module
public import Phase118

@[expose] public section

/-! Any two vertices have a common neighbour, so the reversals of all their outgoing phases agree. The common phase is its own inverse. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C : Type} [Fintype C] {d : ℕ} {N : C → Finset C}
  {E : C → (Fin d → C) → Prop} {μ : marked118 C d → ℝ}
  {χ : C → C → ℂ}

omit [Fintype C] in
theorem phase_equal118 (hs : ∀ a b, b ∈ N a ↔ a ∈ N b)
    (hc : ∀ a b, ∃ c, c ∈ N a ∧ c ∈ N b)
    (hr : ∀ a b, χ a b * χ b a = 1)
    (hrow : ∀ a b c, b ∈ N a → c ∈ N a → χ a b = χ a c)
    (a b i j : C) (hb : b ∈ N a) (hj : j ∈ N i) :
    χ a b = χ i j := by
  obtain ⟨c,ha,hi⟩ := hc a i
  have hci := hrow c a i ((hs a c).mp ha) ((hs i c).mp hi)
  have hh := hr a c
  rw [hci] at hh
  rw [hrow a b c hb ha,hrow i j c hj hi]
  exact mul_right_cancel₀ (right_ne_zero_of_mul ((hr i c).trans_ne one_ne_zero)) (hh.trans (hr i c).symm)

theorem phase_sign118 [Nonempty C] (hs : ∀ a b, b ∈ N a ↔ a ∈ N b)
    (hc : ∀ a b, ∃ c, c ∈ N a ∧ c ∈ N b)
    (hsp : spare118 d N E) (hm : Law μ)
    (hp : ∀ a z, E a z → 0 < μ (a,z)) (hu : ∀ a b, ‖χ a b‖ = 1)
    (hr : ∀ a b, χ a b * χ b a = 1) (he : ‖char118 μ χ‖ = 1) :
    ∃ t : ℂ, (t = 1 ∨ t = -1) ∧ ∀ a b, b ∈ N a → χ a b = t := by
  obtain ⟨a⟩ := ‹Nonempty C›
  obtain ⟨b,hb,_⟩ := hc a a
  have h (i j) (hj : j ∈ N i) := phase_equal118 hs hc hr (phase_row118 hsp hm hp hu he)
    i j a b hj hb
  have he' := hr a b
  rw [h b a ((hs a b).mp hb),←sq] at he'
  exact ⟨χ a b,sq_eq_one_iff.mp he',h⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.phase_equal118
#print axioms PaperB.Overlap107.phase_sign118
