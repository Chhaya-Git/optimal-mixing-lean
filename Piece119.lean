module
public import Mesh119
public import Parity119
public import Shift119

@[expose] public section

/-! Dominate the grid pointwise by the two translated Gaussian products and the geometric error. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C : Type} [Fintype C] {d : ℕ} {N : C → Finset C}
  {μ ν : marked118 C d → ℝ} {E : C → (Fin d → C) → Prop}
  {t : reps118 N → ℂ}
variable {m n : ℕ} {r c ρ : ℝ}

theorem grid_near119 (hc : 0 < c) (hr : 0 < r)
    (h : ∀ u : reps118 N → ℝ, ‖u‖ ≤ r →
      ‖series118 N ν (fun e => Complex.exp (u e * Complex.I))‖ ≤ exp (-c*‖u‖^2))
    (a : reps118 N → Fin m)
    (ha : ‖(fun i => root119 m (a i)) - (1 : reps118 N → ℂ)‖ ≤ r/2) (n : ℕ) :
    ‖series118 N ν (fun i => root119 m (a i))‖^n ≤
      mesh119 n (c/((Fintype.card (reps118 N):ℝ)+1)) a := by
  have hh := h (fun i => arc119 (a i)) (arc_close119 a hr ha)
  simp only [arc_root119] at hh
  exact (pow_le_pow_left₀ (norm_nonneg _) hh n).trans (mesh_bound119 hc a n)

theorem grid_piece119 (hs : ∀ i j, j ∈ N i ↔ i ∈ N j)
    (hn : ∀ i, i ∉ N i) (hv : Law ν)
    (hl : ∀ a z, 0 < ν (a,z) → ∀ i, z i ∈ N a)
    (hc : 0 < c) (hr : 0 < r) (hp : 0 ≤ ρ)
    (h : ∀ u : reps118 N → ℝ, ‖u‖ ≤ r →
      ‖series118 N ν (fun e => Complex.exp (u e * Complex.I))‖ ≤ exp (-c*‖u‖^2))
    (ha : ∀ t : reps118 N → ℂ, (∀ e, ‖t e‖ = 1) →
      r/2 ≤ ‖t - 1‖ → r/2 ≤ ‖t + 1‖ → ‖series118 N ν t‖ ≤ ρ)
    (σ : Equiv.Perm (Fin m)) (hσ : ∀ i, root119 m (σ i) = -root119 m i)
    (a : reps118 N → Fin m) (n : ℕ) :
    let b := c/((Fintype.card (reps118 N):ℝ)+1)
    ‖series118 N ν (fun i => root119 m (a i))‖^n ≤
      mesh119 n b a + mesh119 n b (σ ∘ a) + ρ^n := by
  let b := c/((Fintype.card (reps118 N):ℝ)+1)
  let t := fun i => root119 m (a i)
  have ht (i) : ‖t i‖ = 1 := root_norm119 _
  have h₀ := (mesh_pos119 n b a).le
  have h₁ := (mesh_pos119 n b (σ ∘ a)).le
  have h₂ := pow_nonneg hp n
  rcases le_total ‖t-1‖ (r/2) with h₃|h₃
  · exact (grid_near119 hc hr h a h₃ n).trans
      ((le_add_of_nonneg_right h₁).trans (le_add_of_nonneg_right h₂))

  rcases le_total ‖t+1‖ (r/2) with h₄|h₄
  · have he : (fun i => root119 m ((σ ∘ a) i)) = -t := funext fun i => hσ _
    have hu : ‖(fun i => root119 m ((σ ∘ a) i)) - (1 : reps118 N → ℂ)‖ ≤ r/2 := by
      rw [he,show -t-1 = -(t+1) by abel,norm_neg]
      exact h₄
    have hk := grid_near119 hc hr h (σ ∘ a) hu n
    rw [he,parity119 hs hn hv hl ht,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul] at hk
    exact hk.trans ((le_add_of_nonneg_left h₀).trans (le_add_of_nonneg_right h₂))
  exact (pow_le_pow_left₀ (norm_nonneg _) (ha t ht h₃ h₄) n).trans
    (le_add_of_nonneg_left (add_nonneg h₀ h₁))

end PaperB.Overlap107
#print axioms PaperB.Overlap107.grid_near119
#print axioms PaperB.Overlap107.grid_piece119
