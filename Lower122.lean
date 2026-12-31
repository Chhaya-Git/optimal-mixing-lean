module
public import Minor122
public import Combine122
public import RootMean122
public import Positive122

@[expose] public section

/-! The projected return probability has a matching lower bound on the admissible parity class. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C V J : Type} [Fintype C] [Fintype V] [Fintype J]
  {N : C → Finset C} {F u x : C → C → ℝ} {d : ℕ}
  {M D R : ℝ} {μ : marked118 C d → ℝ}

theorem Model120.lower (H : Model120 N F D M μ)
    (hp : peaks118 N μ) (hd : damped119 N μ) : lower122 N μ := by
  obtain ⟨A,hA,ht⟩ := H.taylor
  obtain ⟨K,hK,hE,h₁⟩ := positive122 (μ:=μ) (N:=N) hA ht
  have hK' : 0 < K := by omega
  obtain ⟨L,hL,h₂⟩ := root_mean122 H.symm H.loop H.legal H.law hp hd K hK'
  let b := 1 / (4 * (K:ℝ)^Fintype.card (reps118 N))
  have hb : 0 < b := by unfold b; positivity
  let ε := b / (2*L)
  have he : 0 < ε := by unfold ε; positivity
  have hε : b/2 = b - ε*L := by unfold ε; field_simp; ring
  obtain ⟨n₀,h₃⟩ := H.minor hp hd he
  refine ⟨b/2,half_pos hb,n₀,?_⟩
  intro V _ _ hV hev
  let n := Fintype.card V
  let m := K*n
  have hn : 0 < n := Fintype.card_pos
  have hm : 0 < m := Nat.mul_pos hK' hn
  have hem : Even m := hE.mul_right _
  have hmn : Fintype.card V*d < m := by
    rw [mul_comm]
    exact Nat.mul_lt_mul_of_pos_right hK hn
  let z (a : reps118 N → Fin m) := series118 N μ (fun i => root119 m (a i))
  have hx (a : reps118 N → Fin m) (ha : ‖fun i => arc119 (a i)‖ ≤
      2*Real.pi/((K:ℝ)*√(n:ℝ))) : 1/4 ≤ (z a ^ n).re := by
    have hi := h₁ n hn _ ha
    simp only [arc_root119] at hi
    exact hi
  rw [hε,return_re122 hmn]
  exact combine122 hK' hn (show m = K*n from rfl)
    (fun a => (z a ^ n).re) (fun a => √(‖z a‖^n)) he (fun _ => by positivity)
    (h₂ n m hn rfl hem) hx (h₃ n m hV hm hem hev)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Model120.lower
