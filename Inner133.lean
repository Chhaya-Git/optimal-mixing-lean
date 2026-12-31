module
public import Cut133
public import Symmetric133

@[expose] public section

/-! Fixed-radius tests of the symmetric counts on exact return. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C V J : Type} [Fintype C] [Fintype V] [Fintype J]
  {d : ℕ} {N : C → Finset C} {F : C → C → ℝ} {D M : ℝ}
  {μ : marked118 C d → ℝ}

def factor133 (N : C → Finset C) (d n : ℕ) (M : ℝ) :=
  exp ((Fintype.card (reps118 N):ℝ)*log (2*Real.pi*((d:ℝ)/M*n))/2 - log 2/2)

def sample133 (V : Type) [Fintype V] (N : C → Finset C) (M : ℝ)
    (μ : marked118 C d → ℝ) (g : (reps118 N → ℝ) → ℝ) :=
  ∑ f : V → marked118 C d, if returns118 N f then
    iid118 μ f * (factor133 N d (Fintype.card V) M * g (sym133 N M f)) else 0

def level133 (N : C → Finset C) (d : ℕ) (M t : ℝ) :=
  (Fintype.card (reps118 N):ℝ)*(((d:ℝ)*M/2)*t^2)

variable [Nonempty V]

theorem Model120.inner133 (H : Model120 N F D M μ) (f : V → marked118 C d)
    (hr : rev115 f) {t L : ℝ} (ht : 0 ≤ t) (hL : level133 N d M t ≤ L)
    (hc : close117 N M (centre115 f) (words115 f) (fluct121 (Fintype.card V) t)) :
    cut133 L (energy133 (sym133 N M f)) = 1 := by
  apply cut_one133
  refine le_trans ?_ hL
  have h := sum_le_sum (s:=univ) (fun b _ => sym_bound133 H.dp H.mp f hr ht hc b)
  simpa only [level133,energy133,sum_const,card_univ,nsmul_eq_mul] using h

theorem Model120.term133 (H : Model120 N F D M μ) (f : V → marked118 C d)
    (hr : rev115 f) (L : ℝ) :
    factor133 N d (Fintype.card V) M * test133 L (sym133 N M f) =
    cut133 L (energy133 (sym133 N M f)) * exp (gaussianLog132 N M f) := by
  rw [gaussian_eq133 H.dp H.mp f hr,exp_add]
  unfold factor133 test133 energy133
  ring

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Model120.inner133
#print axioms PaperB.Overlap107.Model120.term133
