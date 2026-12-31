module
public import Rates72
public import Cost72
public import Ramp72
public import Absorb72
public import Offers72

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Explicit72
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open ScopeH50 Stable65 Mean69 Scale71
variable {n d ℓ A r v ε L T b X : ℝ}


variable {N : ℕ}
theorem check (g : Board A ℓ (exp ℓ) N X) (ht : T ≤ A) (ht' : 0 < T) :
    Mean69.Check (ℓ/A) ℓ 140000 (ThresholdBD50.radius N ℓ) (ThresholdBD50.limit ℓ)
    (1/A^2) (1/A^3) (A^5*(exp ℓ)^2/(N*ℓ^2)) (A^4) T N X (N/exp ℓ)
    (level ℓ A) (2*N*unitCost (level ℓ A) (1/(ℓ/A))) := by
  have ha := g.apos
  have hl := g.pos
  have hn := g.hn
  unfold Mean69.Check
  rw [show 1/(ℓ/A) = A/ℓ by field_simp]
  refine ⟨1/A^7,A^30,1/A^6,A^2,1/A^4,A^5*(exp ℓ)^2/(N*ℓ^2),
    by positivity,(div_le_one (by positivity)).mpr (one_le_pow₀ g.major),g.twice,
    one_le_pow₀ g.major,by positivity,by positivity,by positivity,by positivity,
    g.lowCharge,g.highCharge,le_rfl,g.gap,g.majorPrice,
    ⟨1/A^7,1/A^7,by positivity,g.tiny,g.smallCut,g.minorPrice⟩,by positivity,
    4*(exp ℓ)^3/N,N*ℓ/(8*exp ℓ),level ℓ A+1,ℓ/8,A^2,exp ℓ/10000,
    g.ramp g.lo ?_,g.eta,g.beta,by positivity,by positivity,
    g.plentiful ht ht',g.sparse g.hi,g.many⟩
  linarith only [mul_le_mul_of_nonneg_right g.upper hn.le]
#print axioms check

end Explicit72
