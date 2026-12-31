module
public import Orbit118

@[expose] public section

/-! The two points of modulus one both contribute with positive sign at every admissible size. Elsewhere the modulus is strictly smaller than one. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C : Type} [Fintype C] {d : ℕ} {N : C → Finset C}
  {E : C → (Fin d → C) → Prop} {μ : marked118 C d → ℝ}
  {t : reps118 N → ℂ}

def peaks118 (N : C → Finset C) (μ : marked118 C d → ℝ) :=
  ∀ t : reps118 N → ℂ, (∀ e, ‖t e‖ = 1) →
    (‖series118 N μ t‖ = 1 ↔ (∀ e, t e = 1) ∨ (∀ e, t e = -1)) ∧
    (‖series118 N μ t‖ ≤ 1) ∧
    ∀ n : ℕ, Even (n*d) → ‖series118 N μ t‖ = 1 → (series118 N μ t)^n = 1

theorem peaks_of118 [Nonempty C] (hs : ∀ a b, b ∈ N a ↔ a ∈ N b)
    (hn : ∀ a, a ∉ N a) (hc : ∀ a b, ∃ c, c ∈ N a ∧ c ∈ N b)
    (hsp : spare118 d N E) (hm : Law μ)
    (hp : ∀ a z, E a z → 0 < μ (a,z)) (hl : ∀ a z, 0 < μ (a,z) → ∀ i, z i ∈ N a) :
    peaks118 N μ := by
  intro t ht
  have h := series_sign118 hs hc hsp hm hp ht
  have ha := series_at118 hs hn hm hl ht (s:=1) (Or.inl rfl)
  have hb := series_at118 hs hn hm hl ht (s:=-1) (Or.inr rfl)
  refine ⟨⟨h,?_⟩,?_,?_⟩
  · rintro (he|he)
    · simp [ha he]
    simp [hb he]
  · rw [series_eq118 μ ht]
    exact peak_le118 hm (fun p _ => phase_norm118 (directed_norm118 ht) p)
  intro n hn' he
  rcases h he with h₁|h₂
  · rw [ha h₁,one_pow,one_pow]
  rw [hb h₂,←pow_mul,mul_comm d n,hn'.neg_one_pow]

theorem Experiment118.positive {W : ℝ} (H : Experiment118 E μ W) (a z) (h : E a z) :
    0 < μ (a,z) := by
  rw [H.flat a z h]
  exact one_div_pos.mpr H.pos

theorem one_peaks118 {q : ℕ} (hq : 3 ≤ q) (hd : q ≤ d) :
    peaks118 oneN117 (oneμ118 d q) := by
  have : NeZero q := ⟨by omega⟩
  have H := one_exp118 hq (by omega : q-1 ≤ d)
  exact peaks_of118 one_sym117 (fun i h => (one_mem117 _ _).mp h rfl)
    (third_one118 hq) (one_spare118 hq hd) H.law H.positive
    (fun a z h i => (one_mem117 _ _).mpr ((H.legal _ _ h).1 i))

theorem two_peaks118 {q : ℕ} (hq : 3 ≤ q) (hd : q ≤ d) :
    peaks118 twoN117 (twoμ118 d q) := by
  have : NeZero q := ⟨by omega⟩
  have H := two_exp118 hq (by omega : q-1 ≤ d)
  exact peaks_of118 two_sym117 (fun i h => ((two_mem117 _ _).mp h).1 rfl)
    (third_two118 hq) (two_spare118 hq hd) H.law H.positive
    (fun a z h i => (two_mem117 _ _).mpr ((H.legal _ _ h).1 i))

end PaperB.Overlap107
#print axioms PaperB.Overlap107.peaks_of118
#print axioms PaperB.Overlap107.Experiment118.positive
#print axioms PaperB.Overlap107.one_peaks118
#print axioms PaperB.Overlap107.two_peaks118
