module
public import Fine108
public import PermProfile108

@[expose] public section

/-! Localisation needs one covering estimate for aligned profiles.
Relabelling transports the entire word distribution and preserves its rate. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}


def defects (x : Fin q → Fin q → ℝ) :=
  ((J x)ᶜ.card:ℝ) + (∑ i ∈ J x, (1-R x i i))

def MassBound (x : Fin q → Fin q → ℝ) :=
  defects x ≤ (q:ℝ)^(9/10:ℝ)

def Covers (d q : ℕ) : Prop :=
  ∀ {x : Fin q → Fin q → ℝ} {P : Cell q → (Fin d → Cell q) → ℝ},
    Profile x P → Aligned x → CoverInput x P

variable {ℓ r : ℝ}
theorem Profile.close108 (D : Profile x P) (H : Scale d q ℓ r)
    (ha : Aligned x) (hs : 0 ≤ Draw84.rate d q) (hc : 2*Draw84.rate d q ≤ phi x P)
    (hk : CoverInput x P) (hd : 0 < dev x) : MassBound x :=
  D.close_explicit H.big (by linarith only [H.big] : (10:ℝ)^7 ≤ ℓ)
    H.loglo H.lower (H.fine hs) hc
    (D.coarse108 H (fun i hi => (ha.diagonal i).mp hi) hs hk) hd

theorem Profile.localise108 (D : Profile x P) (hl : 10^36 ≤ ℓ)
    (he : ℓ = log (d:ℝ)) (hr : r = (d:ℝ)/q) (hb : |r - (ℓ - 2*log ℓ + log 2)| ≤ 1/10)
    (hs : 0 ≤ Draw84.rate d q) (hc : 2*Draw84.rate d q ≤ phi x P)
    (hk : Covers d q) (hd : 0 < dev x) :
    ∃ σ : Equiv.Perm (Fin q), Aligned (permuteCols x σ) ∧ MassBound (permuteCols x σ) := by
  obtain ⟨σ,P',D',ha,hp⟩ := D.align
  exact ⟨σ,ha,D'.close108 (scale_of_band D.bal.large hl he hr hb) ha hs (by rw [hp];exact hc)
    (hk D' ha) (by rw [dev_permute];exact hd)⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Profile.close108
#print axioms PaperB.Overlap107.Profile.localise108

