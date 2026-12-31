module
public import Loss54

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Rare44 Redraw48 Moves49 Rates49 Lift52
open SparseS50 SourceB50 SelectS50 Incoming50 BulkB50 JointB50
namespace Background54
set_option maxHeartbeats 1500000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
    {b u P R T ℓ : ℝ} {x : V} {i : C} {s t : LState G L}


variable {A : Network V} {κ δ W K : ℝ}
variable (f : LState G L → ℝ)

/-- On insufficient backgrounds the coefficient A₀ is charged only on
their own lifted energy. -/
def Required (u R T ℓ c α δ p η : ℝ) (w : V → V → ℝ) :=
  ∃ b W a k z A₀ : ℝ,
    1 ≤ b ∧ b ≤ u ∧ b ≤ T*ℓ ∧ R*(1+b) ≤ ℓ ∧ 2 ≤ W ∧ u ≤ W*b ∧
    0 ≤ a ∧ 0 ≤ k ∧ 0 ≤ z ∧ 0 ≤ A₀ ∧
    a + A₀*(η+2/ℓ) + z*W*64*(δ/2+p) ≤ c/2 ∧ k*W ≤ α/2 ∧
    ∀ i t, Star53.Star f u b i t w a k z (A₀*charge f u b T ℓ i t)

theorem budget (D : Hyp G A L P R ℓ W T K)
    (hban : ∀ y, ((univ \ L y).card : ℝ) + 1 ≤ ℓ^2)
    (hr : ∀ x i, regular G (mark G L x i) ℓ x)
    (hd : ∀ x, ((G.nb x).card : ℝ) ≤ exp ℓ)
    (hκ : 10000 ≤ κ) (hk : κ ≤ ℓ)
    (hδ : δ ≤ Allowance50.cutoff (Fintype.card V) (exp ℓ) ℓ)
    (hm : Forms50.second (κ*ℓ) f ≤ δ * Rates49.energy (κ*ℓ) f)
    {c α p η : ℝ} {w : V → V → ℝ}
    (ht : ReduceB50.weighted (κ*ℓ) P ℓ f ≤ η * energy (κ*ℓ) f)
    (q : Required f (κ*ℓ) R T ℓ c α δ p η w) :
    Budget f (κ*ℓ) c α δ p w := by
  obtain ⟨b,W',a,k,z,A₀,hb,hu,hT,hR,hW,hw,ha,hk',hz,h₀,hbudget,hm',h⟩ := q
  have hb' : 0 < b := by linarith
  refine ⟨b,W',a,k,z,A₀*(η+2/ℓ),fun i t => A₀*charge f (κ*ℓ) b T ℓ i t,
          hb,hu,hW,hw,ha,hk',hz,hbudget,hm',?_,Star53.per _ _ _ hb' h⟩
  have hrv := D.rank.trans D.le
  have he := (loss f hb' hu hT (by linarith) hrv hR hd).trans
    (SourceB50.joint D hban hr hκ hk f hδ hm)
  simp_rw [mul_left_comm (residual _ _ _) A₀, ← mul_sum]
  rw [mul_assoc A₀ (η+_)]
  apply mul_le_mul_of_nonneg_left _ h₀
  rw [add_mul]
  exact he.trans (add_le_add ht le_rfl)
#print axioms budget
end Background54
