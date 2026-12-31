module
public import Sparse59

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
open Rows55
namespace Trim59
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L M H : ℝ}

structure Ledger (d : Ω → ℝ)
    (L z E h h₀ a k g R : ℝ) where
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
  mark : ∀ i, 0 ≤ j i
  spatial : ∀ i, d i ≤ p + q*j i
  bad : 2050*q*U ≤ β*E + η*h₀ + R
  linear : z+2304*L^2+α+2050*p+β ≤ a
  localD : α+6*(z+152*L)+16*(p+q)*L*H ≤ k
  full : η ≤ g

theorem settle {d : Ω → ℝ} {t : Ω → V → ℝ} {z E h h₀ e I a k g R : ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hl : L ≤ 1/4) (hz : 0 < z)
    (hI : I ≤ 6*h) (b : Ledger d L z E h h₀ a k g R)
    (sparse : e ≤ b.α*(E+h))
    (ha : mean μ (Next57.norm2 t) ≤ 1025*E + 8*L*b.H*h)
    (hq' : mean μ (fun i => b.j i * Next57.norm2 t i) ≤ 1025*b.U + 8*L*b.H*h) :
    e + (z+152*L)*I + mean μ (Fields.penalty L d t) ≤
        (a-(z+2304*L^2))*E + k*h + g*h₀ + R := by
  obtain ⟨hL,hH,hp,hq⟩ := b.pos
  obtain ⟨he,hh,hg⟩ := b.nn
  have hu : ∀ i, 0 ≤ Next57.norm2 t i := fun i => sum_nonneg fun _ _ => sq_nonneg _
  have u := Rows55.two hμ hl hp hq b.mark b.spatial hu
  have sa := mul_le_mul_of_nonneg_left ha hp
  have sq := mul_le_mul_of_nonneg_left hq' hq
  change mean μ (Fields.penalty L d t) ≤ _ at u
  have hi := mul_le_mul_of_nonneg_left (hI) (by positivity : 0 ≤ z+152*L)
  linarith only [sa,sq,u,sparse,b.bad,hi,mul_le_mul_of_nonneg_right b.linear he,
    mul_le_mul_of_nonneg_right b.localD hh,mul_le_mul_of_nonneg_right b.full hg]
#print axioms settle
end Trim59
