module
public import Index134
public import Combine134
public import Doubly134
public import Tensor134
public import Product134

@[expose] public section

/-! Cancellation of the two single-coordinate determinants in the moment ratio. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 350000

open scoped Kronecker
open Matrix Filter
variable {d q : ℕ} {ℓ r : ℝ}

def first134 (d q : ℕ) := constant134 oneN117 (mOne117 q) (oneμ118 d q)
def second134 (d q : ℕ) := constant134 twoN117 (mTwo117 q) (twoμ118 d q)
def ratio134 (d q : ℕ) := second134 d q / (first134 d q)^2

def kernel134 (q : ℕ) (θ : ℝ) := transfer134 (@oneN117 q) (jump116 θ) - uniform134 (oriented134 (@oneN117 q))
def pairDet134 (d q : ℕ) :=
  let S := kernel134 q (theta116 d (q-1))
  (1 - ((d:ℝ)-1) • (S ⊗ₖ S)).det

theorem jump_sym134 (θ : ℝ) (i j : Fin q) : jump116 θ i j = jump116 θ j i := by
  simp only [jump116,eq_comm]

theorem pair_jump_sym134 (θ : ℝ) (i j : Cell q) : pairJump117 θ i j = pairJump117 θ j i := by
  rw [pairJump117,pairJump117,jump_sym134 θ i.1,jump_sym134 θ i.2]

theorem Scale.params134 (H : Scale d q ℓ r) : 3 ≤ q ∧ q ≤ d :=
  ⟨H.params117.1,by exact_mod_cast (show (q:ℝ) ≤ d by linarith only [H.dp,H.qp])⟩

theorem Scale.first134_pos (H : Scale d q ℓ r) : 0 < first134 d q := by
  obtain ⟨hq,hd⟩ := H.params134
  exact H.one_model120.constant_pos134 (one_peaks118 hq hd) (one_damped119 hq hd)

theorem Scale.second134_pos (H : Scale d q ℓ r) : 0 < second134 d q := by
  obtain ⟨hq,hd⟩ := H.params134
  exact H.two_model120.constant_pos134 (two_peaks118 hq hd) (two_damped119 hq hd)

theorem Scale.ratio_limit134 (H : Scale d q ℓ r) :
    Tendsto (local130 d q) (evenSizes115 d) (nhds (ratio134 d q)) := by
  obtain ⟨hq,hd⟩ := H.params134
  exact (H.two_model120.local134 (two_peaks118 hq hd) (two_damped119 hq hd)).div
    ((H.one_model120.local134 (one_peaks118 hq hd) (one_damped119 hq hd)).pow 2)
    (pow_ne_zero 2 H.first134_pos.ne')

theorem split_det134 {a b t z : ℝ} (ha : 0 < a) (h : a^2*t = 1)
    (k : b^2*(z*t^2) = 1) : (b/a^2)^2*z = 1 := by
  have ht : t = 1/a^2 := by rw [eq_div_iff (by positivity),mul_comm,h]
  rw [ht] at k
  rw [div_pow,div_mul_eq_mul_div]
  rw [div_pow,one_pow,←mul_div_assoc,mul_one,←mul_div_assoc] at k
  exact k

theorem Scale.pair_det134 (H : Scale d q ℓ r) :
    ratio134 d q ^ 2 * pairDet134 d q = 1 := by
  obtain ⟨hq,hd⟩ := H.params134
  let θ := theta116 d (q-1)
  let B := oriented134 (@oneN117 q)
  have : Nonempty B := H.one_model120.nonempty134
  have h₁ := H.one_model120.index134 (one_peaks118 hq hd) (one_damped119 hq hd)
    (jump_sym134 θ) (Equiv.refl (oriented134 (@oneN117 q)))
    (transfer134 (@oneN117 q) (jump116 θ)) (fun _ _ => rfl) (right134 q θ)
  have h₂ := H.two_model120.index134 (two_peaks118 hq hd) (two_damped119 hq hd)
    (pair_jump_sym134 θ) (Equiv.refl (oriented134 (@twoN117 q)))
    (transfer134 (@twoN117 q) (pairJump117 θ)) (fun _ _ => rfl) (pair_right134 q θ)
  rw [combine134 q ((d:ℝ)-1) θ] at h₂
  exact split_det134 H.first134_pos h₁ h₂

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.first134_pos
#print axioms PaperB.Overlap107.Scale.second134_pos
#print axioms PaperB.Overlap107.Scale.ratio_limit134
#print axioms PaperB.Overlap107.Scale.pair_det134
