module
public import Main119

@[expose] public section

/-! Taking the square root of each Fourier summand halves the Gaussian
exponent and replaces the away-from-peak factor by its square root.
The power of the sample size in the average stays the same. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000
variable {C : Type} [Fintype C] {d : ℕ} {N : C → Finset C}
  {μ : marked118 C d → ℝ}

theorem mesh_half122 {B : Type} [Fintype B] {m : ℕ} (n : ℕ) (b : ℝ)
    (a : B → Fin m) :
    (mesh119 n (b/2) a)^2 = mesh119 n b a := by
  rw [mesh119,mesh119,sq,←prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [←exp_add]
  congr 1
  ring

theorem root_piece122 {B : Type} [Fintype B] {m n : ℕ} {b ρ x : ℝ}
    (hρ : 0 ≤ ρ) (a a' : B → Fin m)
    (h : x ≤ mesh119 n b a + mesh119 n b a' + ρ^n) :
    √x ≤ mesh119 n (b/2) a + mesh119 n (b/2) a' + (√ρ)^n := by
  have h₁ := (mesh_pos119 n (b/2) a).le
  have h₂ := (mesh_pos119 n (b/2) a').le
  have h₃ := pow_nonneg (sqrt_nonneg ρ) n
  have hs : ((√ρ)^n)^2 = ρ^n := by
    rw [←pow_mul,mul_comm n, pow_mul,sq_sqrt hρ]
  rw [sqrt_le_iff]
  refine ⟨by positivity,h.trans ?_⟩
  rw [←mesh_half122 n b a,←mesh_half122 n b a',←hs]
  linarith only [mul_nonneg h₁ h₂,mul_nonneg (add_nonneg h₁ h₂) h₃]

theorem root_mean122 (hs : ∀ i j, j ∈ N i ↔ i ∈ N j) (hn : ∀ i, i ∉ N i)
    (hl : ∀ a z, 0 < μ (a,z) → ∀ i, z i ∈ N a) (hm : Law μ)
    (hp : peaks118 N μ) (hd : damped119 N μ) (K : ℕ) (hK : 0 < K) :
    ∃ L : ℝ, 0 < L ∧ ∀ n m : ℕ, 0 < n → m = K*n → Even m →
      √(n:ℝ) ^ Fintype.card (reps118 N) *
        ((∑ a : reps118 N → Fin m, √(‖series118 N μ (fun i => root119 m (a i))‖ ^ n)) /
          (m:ℝ)^Fintype.card (reps118 N)) ≤ L := by
  obtain ⟨c,r,hc,hr,h₁⟩ := hd
  obtain ⟨ρ,hρ,hr',h₂⟩ := away119 hp (half_pos hr)
  let B := Fintype.card (reps118 N)
  let b := c/((B:ℝ)+1)
  have hb : 0 < b/2 := by unfold b; positivity
  have hρ' : √ρ < 1 := by
    rw [sqrt_lt' zero_lt_one]
    simpa using hr'
  obtain ⟨A,hA,h₃⟩ := away_power119 B (sqrt_nonneg ρ) hρ'
  refine ⟨2*(peakCost119 K (b/2))^B + A,
    add_pos (mul_pos (by norm_num) (pow_pos (cost_pos119 K hb) _)) hA,?_⟩
  intro n m hn' hm' hem
  have hself (p) : μ p ≤ 2*μ p := by linarith only [hm.nn p]
  obtain ⟨σ,hσ⟩ := half_shift119 (hm'.symm ▸ Nat.mul_pos hK hn') hem
  exact average119 hK hn' hm' hb (h₃ n) σ
    (fun a : reps118 N → Fin m => √(‖series118 N μ (fun i => root119 m (a i))‖ ^ n))
    (fun a => root_piece122 hρ a (σ ∘ a)
      (grid_piece119 hs hn hm hl hc hr hρ (h₁ μ hm hself) h₂ σ hσ a n)) le_rfl

end PaperB.Overlap107
#print axioms PaperB.Overlap107.mesh_half122
#print axioms PaperB.Overlap107.root_piece122
#print axioms PaperB.Overlap107.root_mean122
