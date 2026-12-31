module
public import Shift132

@[expose] public section

/-! Logarithmic weight on the reversal event with the exact finite-size correction. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C V J : Type} [Fintype C] [Fintype V] [Fintype J]
  {d : ℕ} {N : C → Finset C} {F : C → C → ℝ} {D M : ℝ}
  {μ : marked118 C d → ℝ}

def raw132 (a : ℝ) (n j : ℕ) : ℝ :=
  let u := a*(n:ℝ)
  let x := offset132 u j
  u*((1+x)*log (1+x)-x)+corr120 j

def quad132 (a : ℝ) (n j : ℕ) : ℝ :=
  let u := a*(n:ℝ)
  let x := offset132 u j
  u*x^2/2 + log (2*Real.pi*u)/2

def gaussianLog132 (N : C → Finset C) (M : ℝ) (f : V → marked118 C d) :=
  (∑ b : reps118 N, quad132 ((d:ℝ)/M) (Fintype.card V) (hist115 (ports115 f) b.val)) -
    log 2/2

theorem Model120.identity132 [Nonempty V] (H : Model120 N F D M μ)
    (e : J × Bool ≃ V × Fin d) (f : V → marked118 C d)
    (hv : ∀ v i, (f v).2 i ∈ N (f v).1) (hr : rev115 f) :
    log (M ^ Fintype.card J * weight118 J N f) =
      (∑ b : reps118 N, raw132 ((d:ℝ)/M) (Fintype.card V) (hist115 (ports115 f) b.val)) -
        log 2/2 + rem120 (Fintype.card J) - rem120 (2*Fintype.card J) := by
  have hn : Fintype.card V * d = 2*Fintype.card J := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using half_card120 e
  have hm : 0 < Fintype.card J := by
    have hp := Nat.mul_pos (Fintype.card_pos (α:=V)) H.dp
    omega
  have he : 2*(Fintype.card J:ℝ)/M = (d:ℝ)/M*Fintype.card V := by
    have hc : (Fintype.card V:ℝ)*d = 2*(Fintype.card J:ℝ) := by exact_mod_cast hn
    rw [←hc]
    ring
  have ht := expand132 hm H.mp H.card132 _ (mult120 e H.dp H.symm H.loop f hv hr)
  dsimp only at ht
  rw [he] at ht
  rw [weight118,half_card120 e]
  exact ht

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Model120.identity132
