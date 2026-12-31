module
public import Upper119

@[expose] public section

/-! Both decoration experiments have the expected upper exponent for return. The same bound holds for every real score with bounded oscillation on the legal support. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C : Type} [Fintype C] {d : ℕ} {N : C → Finset C}
  {μ ν : marked118 C d → ℝ} {E : C → (Fin d → C) → Prop}
  {t : reps118 N → ℂ}
variable {q : ℕ}

theorem one_upper119 (hq : 3 ≤ q) (hd : q ≤ d) : upper119 oneN117 (oneμ118 d q) :=
  upper_of119 one_sym117 (fun i h => (one_mem117 i i).mp h rfl)
    (one_exp118 hq (by omega)).law (one_peaks118 hq hd) (one_damped119 hq hd)

theorem two_upper119 (hq : 3 ≤ q) (hd : q ≤ d) : upper119 twoN117 (twoμ118 d q) :=
  upper_of119 two_sym117 (fun i h => ((two_mem117 i i).mp h).1 rfl)
    (two_exp118 hq (by omega)).law (two_peaks118 hq hd) (two_damped119 hq hd)

def tiltBound119 (N : C → Finset C) (μ : marked118 C d → ℝ) :=
  ∃ L : ℝ, 0 < L ∧ ∀ (V : Type) [Fintype V] [Nonempty V] (T : marked118 C d → ℝ),
    (∀ a b, 0 < μ a → 0 < μ b → T a - T b ≤ log 2) →
    √(Fintype.card V:ℝ) ^ Fintype.card (reps118 N) *
      returnMass119 V N (tilt119 μ T) ≤ L

theorem tilt_bound119 (hu : upper119 N μ) (hm : Law μ)
    (hl : ∀ a z, 0 < μ (a,z) → ∀ i, z i ∈ N a) :
    tiltBound119 N μ := by
  obtain ⟨L,hL,h⟩ := hu
  refine ⟨L,hL,?_⟩
  intro V _ _ T ht
  obtain ⟨hv,hp⟩ := tilted119 hm T
  exact h _ hv (retained119 hm ht) (fun a z hz => hl a z ((hp _).mp hz)) V

theorem both_tilts119 (hq : 3 ≤ q) (hd : q ≤ d) :
    tiltBound119 oneN117 (oneμ118 d q) ∧ tiltBound119 twoN117 (twoμ118 d q) := by
  have H := one_exp118 hq (by omega : q-1 ≤ d)
  have G := two_exp118 hq (by omega : q-1 ≤ d)
  exact ⟨tilt_bound119 (one_upper119 hq hd) H.law
    (fun a z h i => (one_mem117 _ _).mpr ((H.legal _ _ h).1 i)),
    tilt_bound119 (two_upper119 hq hd) G.law
    (fun a z h i => (two_mem117 _ _).mpr ((G.legal _ _ h).1 i))⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.one_upper119
#print axioms PaperB.Overlap107.two_upper119
#print axioms PaperB.Overlap107.tilt_bound119
#print axioms PaperB.Overlap107.both_tilts119
