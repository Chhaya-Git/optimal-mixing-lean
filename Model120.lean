module
public import Shell120
public import Main119
public import Score120

@[expose] public section

/-! Common assumptions on the two decoration laws. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C V J : Type} [Fintype C] [Fintype V] [Fintype J]
  {N : C → Finset C} {F u x : C → C → ℝ} {d : ℕ}
  {M D R : ℝ} {μ : marked118 C d → ℝ}

structure Model120 (N : C → Finset C) (F : C → C → ℝ) (D M : ℝ)
    (μ : marked118 C d → ℝ) : Prop where
  symm : ∀ i j, j ∈ N i ↔ i ∈ N j
  loop : ∀ i, i ∉ N i
  card : ∀ i, ((N i).card:ℝ) = D
  dp : 0 < d
  pos : 0 < D
  mp : 0 < M
  size : M = (Fintype.card C:ℝ)*D
  law : Law μ
  legal : ∀ a z, 0 < μ (a,z) → ∀ i, z i ∈ N a
  mean : ∀ u, (∑ i, rowMass117 N u i) = 0 →
    (∑ p, μ p * score117 d M u p) = 0
  second : ∀ u, (∑ p, μ p * (score117 d M u p)^2) =
    (d:ℝ)*M*varForm117 N F d u
  witness : ∀ x, (∀ i j, x i j = x j i) → (∑ i, rowMass117 N x i) = 0 →
    witness117 N F D d x
  upper : upper119 N μ

def Y120 (d : ℕ) (M R : ℝ) (u : C → C → ℝ) (p : marked118 C d) := R * score117 d M u p

namespace Model120
variable (H : Model120 N F D M μ)
include H

theorem degree : 1 ≤ (d:ℝ) := by exact_mod_cast H.dp

theorem eta : 0 < 1/(100*(d:ℝ)) ∧ 1/(100*(d:ℝ)) ≤ 1/2 := by
  have hd := H.degree
  have hd' := H.dp
  exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) (by linarith only [hd])⟩

theorem small (hu : allowed120 N u) (hR : 0 ≤ R) (hr : 2*R ≤ radius117 d M) :
    ∀ p, 0 < μ p → |Y120 d M R u p| ≤ (1/(100*(d:ℝ)))/4 := by
  rintro ⟨a,z⟩ hz
  have hd : 0 < (d:ℝ) := by exact_mod_cast H.dp
  have hM := H.mp
  have he : M * ((d:ℝ) * (2*radius117 d M)) = (1/(100*(d:ℝ)))/4 := by
    unfold radius117
    field_simp
    ring
  rw [Y120,score117,abs_mul,abs_mul,abs_of_nonneg hR,abs_of_pos hM,←he]
  have hh : |∑ i, u a (z i)| ≤ (d:ℝ)*4 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa using sum_le_sum (s:=univ) (fun i _ => hu.2 _ _ (H.legal a z hz i))
  calc
    _ ≤ R * (M * ((d:ℝ)*4)) := by gcongr
    _ = M * ((d:ℝ) * (2*(2*R))) := by ring
    _ ≤ _ := by gcongr
end Model120

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Model120.degree
#print axioms PaperB.Overlap107.Model120.eta
#print axioms PaperB.Overlap107.Model120.small
