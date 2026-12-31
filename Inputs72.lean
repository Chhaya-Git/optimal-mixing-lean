module
public import Combine72

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Explicit72
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open ScopeH50 Stable65 Mean69 Scale71
variable {n d ℓ A r v ε L T b X : ℝ}


variable {N Q D m J : ℕ} {R K : ℝ}

theorem inputs (g : Board A ℓ (exp ℓ) N X) (ht : T ≤ A) (ht' : 1 ≤ T)
    (hr : 2*R ≤ A) (hmin : 10^36 ≤ ℓ) :
    Mean69.Scalars R T ℓ 10000 (1/10^10) (1/100) (Allowance50.cutoff N (exp ℓ) ℓ)
    140000 (ThresholdBD50.radius N ℓ) (ThresholdBD50.limit ℓ) N X (N/exp ℓ) (ℓ/A)
    (level ℓ A) (2*N*unitCost (level ℓ A) (1/(ℓ/A))) := by
  have ha := g.apos
  have hl := g.pos
  have hn := g.hn
  have hp := g.ample (by decide : 1 < 100)
  refine ⟨A^2,1/A^2,1/A^3,A^5*(exp ℓ)^2/(N*ℓ^2),A^4,?_,?_,?_,?_,?_,?_,
    by positivity,by positivity,by positivity,by positivity,
    g.pay rfl hmin,g.spare,check g ht (by linarith only [ht'])⟩
  · rw [le_div_iff₀ ha];linarith only [hp,ha]
  · rw [div_le_iff₀ ha];linarith only [mul_le_mul_of_nonneg_left g.major hl.le,hl]
  · rw [div_le_iff₀ ha]
    have he := mul_le_mul ht' g.major zero_le_one (by linarith only [ht'] : 0 ≤ T)
    linarith only [mul_le_mul_of_nonneg_left he hl.le]
  · have hle : A ≤ ℓ := by linarith only [hp,g.apos]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hr (show 0 ≤ A+ℓ by positivity),
      mul_le_mul_of_nonneg_left hle ha.le]
  · linarith only [g.big,g.mg (by decide : 1 ≤ 2)]
  field_simp
  linarith only [g.big]
#print axioms inputs

theorem actual (H : RegimeF50.Regime N D Q m J ℓ K) (g : Giant A ℓ) :
    Board A ℓ (exp ℓ) N (↑(2*m*(J-1):ℕ)) := by
  refine ⟨g,?_,?_,?_⟩
  · rw [H.degree];exact H.range.data.large
  · rw [H.degree];exact H.size
  have hp := ChoicesM50.pins H.range.data H.budget
  have ht : 2*m*(J-1) ≤ 4*m*(J-1) := by gcongr;norm_num
  have he : exp ℓ ≤ ℓ*(1+exp ℓ) :=
    le_trans (by linarith : exp ℓ ≤ 1+exp ℓ)
      (le_mul_of_one_le_left (by positivity) g.hl)
  exact (mul_le_mul he ((Nat.cast_le.mpr ht).trans
    (le_add_of_nonneg_right zero_le_one)) (by positivity) (by have := g.pos;positivity)).trans hp

theorem shape (H : RegimeF50.Regime N D Q m J ℓ K) (g : Giant A ℓ) :
    Scale71.Shape N D ℓ (1/(ℓ/A)) (level ℓ A) := by
  have hl := g.pos
  have ha := g.apos
  rw [show 1/(ℓ/A)=A/ℓ by field_simp]
  refine ⟨H.range.data,g.width.1,g.width.2,g.lo,g.hi,?_⟩
  rw [← H.degree];exact g.lower
#print axioms shape

end Explicit72
