module
public import Price55

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Rows55
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L M H : ℝ}


def norm2 (t : Ω → V → ℝ) (i : Ω) := ∑ x, t i x ^ 2

structure Account (V : Type*) [Fintype V] (μ d : Ω → ℝ) (t : Ω → V → ℝ)
    (L z E h h₀ e I a k g R : ℝ) where
  H : ℝ
  p : ℝ
  q : ℝ
  j : Ω → ℝ
  U : ℝ
  α : ℝ
  β : ℝ
  η : ℝ
  pos : 0 ≤ L ∧ 0 ≤ H ∧ 0 ≤ p ∧ 0 ≤ q
  nn : 0 ≤ E ∧ 0 ≤ h ∧ 0 ≤ h₀
  sparse : e ≤ α*(E+h)
  branch : Branches V I h
  mark : ∀ i, 0 ≤ j i
  spatial : ∀ i, d i ≤ p + q*j i
  all : Rows Ω V L H (mean μ (norm2 t)) E h
  high : Rows Ω V L H (mean μ (fun i => j i * norm2 t i)) U h
  bad : 2050*q*U ≤ β*E + η*h₀ + R
  linear : z+2304*L^2+α+2050*p+β ≤ a
  localD : α+6*(z+152*L)+16*(p+q)*L*H ≤ k
  full : η ≤ g

theorem pay {d : Ω → ℝ} {t : Ω → V → ℝ} {z E h h₀ e I a k g R : ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hl : L ≤ 1/4) (hz : 0 < z)
    (b : Account V μ d t L z E h h₀ e I a k g R) :
    e + (z+152*L)*I + mean μ (Fields.penalty L d t) ≤
        (a-(z+2304*L^2))*E + k*h + g*h₀ + R := by
  obtain ⟨hL,hH,hp,hq⟩ := b.pos
  obtain ⟨he,hh,hg⟩ := b.nn
  have hu : ∀ i, 0 ≤ norm2 t i := fun i => sum_nonneg fun _ _ => sq_nonneg _
  have u := charge hμ hL hl hH hp hq b.mark b.spatial hu b.all b.high
  change mean μ (Fields.penalty L d t) ≤ _ at u
  have hi := mul_le_mul_of_nonneg_left (incident_bound b.branch) (by positivity : 0 ≤ z+152*L)
  linarith only [u,b.sparse,b.bad,hi,mul_le_mul_of_nonneg_right b.linear he,
    mul_le_mul_of_nonneg_right b.localD hh,mul_le_mul_of_nonneg_right b.full hg]
#print axioms pay
end Rows55
