module
public import Average119
public import Return119
public import Reweight119

@[expose] public section

/-! Uniform upper bound for exact reversal, under any change of law retaining at least half the mass of each original atom and respecting compatibility. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C : Type} [Fintype C] {d : ℕ} {N : C → Finset C}
  {μ ν : marked118 C d → ℝ} {E : C → (Fin d → C) → Prop}
  {t : reps118 N → ℂ}

def upper119 (N : C → Finset C) (μ : marked118 C d → ℝ) :=
  ∃ L : ℝ, 0 < L ∧ ∀ ν : marked118 C d → ℝ, Law ν → (∀ p, μ p ≤ 2*ν p) →
    (∀ a z, 0 < ν (a,z) → ∀ i, z i ∈ N a) →
    ∀ (V : Type) [Fintype V] [Nonempty V],
      √(Fintype.card V:ℝ) ^ Fintype.card (reps118 N) * returnMass119 V N ν ≤ L

theorem upper_of119 (hs : ∀ i j, j ∈ N i ↔ i ∈ N j) (hn : ∀ i, i ∉ N i)
    (hm : Law μ) (hp : peaks118 N μ) (hd : damped119 N μ) :
    upper119 N μ := by
  obtain ⟨c,r,hc,hr,h₁⟩ := hd
  obtain ⟨ρ,hρ,hr',h₂⟩ := far119 hm hp (half_pos hr)
  let B := Fintype.card (reps118 N)
  let K := 2*(d+1)
  let b := c/((B:ℝ)+1)
  have hK : 0 < K := by unfold K; omega
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨A,hA,h₃⟩ := away_power119 B hρ hr'
  refine ⟨2*(peakCost119 K b)^B + A,
    add_pos (mul_pos (by norm_num) (pow_pos (cost_pos119 K hb) _)) hA,?_⟩
  intro ν hv ht hl V _ _
  let n := Fintype.card V
  have hV : 0 < n := Fintype.card_pos
  let m := K*n
  have hem : Even m := by
    refine ⟨(d+1)*n,?_⟩
    unfold m K
    ring
  have hmn : n*d < m := by
    rw [mul_comm]
    exact Nat.mul_lt_mul_of_pos_right (by unfold K; omega : d < K) hV
  obtain ⟨σ,hσ⟩ := half_shift119 (by omega : 0 < m) hem
  exact average119 hK hV (show m = K*n from rfl) hb (h₃ n) σ _
    (fun a => grid_piece119 hs hn hv hl hc hr hρ (h₁ ν hv ht) (h₂ ν hv ht) σ hσ a n)
    (return_le119 (V:=V) hmn N ν)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.upper_of119
