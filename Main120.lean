module
public import Dominant120
public import Instances120

@[expose] public section

/-! Gaussian upper estimates for the two tilted, weighted moments on every sufficiently small shell. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C V J : Type} [Fintype C] [Fintype V] [Fintype J]
  {N : C → Finset C} {F u x : C → C → ℝ} {d : ℕ}
  {M D R : ℝ} {μ : marked118 C d → ℝ}

def shellBound120 (N : C → Finset C) (M : ℝ) (μ : marked118 C d → ℝ) :=
  ∃ K : ℝ, 0 < K ∧ ∀ (V J : Type) [Fintype V] [Nonempty V] [Fintype J],
    (J × Bool ≃ V × Fin d) → ∀ R : ℝ, 0 < R → 2*R ≤ radius117 d M →
      shellMean120 V J N M R μ ≤ K * decay120 (Fintype.card V) M R

theorem Model120.shell (H : Model120 N F D M μ) : shellBound120 N M μ := by
  obtain ⟨S,ha,hs⟩ := cover120 H.card H.pos H.degree H.mp H.witness
  obtain ⟨L,hL,hl⟩ := H.upper
  have hp : 0 < prefactor120 N d := exp_pos _
  refine ⟨prefactor120 N d * ((S.card:ℝ)*L+1), by positivity, ?_⟩
  intro V J _ _ _ e R hR hr
  have hb (u) (hu : u ∈ S) := by
    obtain ⟨hm,ht⟩ := tilted119 H.law (Y120 d M R u)
    exact hl _ hm (H.retained (ha _ hu) hR.le hr)
      (fun a z hz => H.legal a z ((ht _).mp hz)) V
  have ht := (sum_le_sum hb)
  rw [sum_const,nsmul_eq_mul] at ht
  have hdec : 0 < decay120 (Fintype.card V) M R := exp_pos _
  refine (H.dominant e hR hr ha hs).trans ?_
  exact (mul_le_mul_of_nonneg_left (ht.trans (le_add_of_nonneg_right zero_le_one))
    (mul_pos hp hdec).le).trans_eq (by ring)

theorem Scale.both_shells120 {q : ℕ} {ℓ r : ℝ} (H : Scale d q ℓ r) :
    shellBound120 oneN117 (mOne117 q) (oneμ118 d q) ∧
    shellBound120 twoN117 (mTwo117 q) (twoμ118 d q) :=
  ⟨H.one_model120.shell,H.two_model120.shell⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Model120.shell
#print axioms PaperB.Overlap107.Scale.both_shells120
