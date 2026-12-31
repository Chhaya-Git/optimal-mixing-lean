module
public import Point120
public import Cover120

@[expose] public section

/-! Bound an entire shell by a fixed finite sum of return weights. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C V J : Type} [Fintype C] [Fintype V] [Fintype J]
  {N : C → Finset C} {F u x : C → C → ℝ} {d : ℕ}
  {M D R : ℝ} {μ : marked118 C d → ℝ}
variable [Nonempty V]

def annulus120 (N : C → Finset C) (M R : ℝ) (f : V → marked118 C d) :=
  returns118 N f ∧ ¬close117 N M (centre115 f) (words115 f) R ∧
    close117 N M (centre115 f) (words115 f) (2*R)

def shellMean120 (V J : Type) [Fintype V] [Fintype J] (N : C → Finset C)
    (M R : ℝ) (μ : marked118 C d → ℝ) :=
  ∑ f : V → marked118 C d, if annulus120 N M R f then
    iid118 μ f * (M^Fintype.card J * weight118 J N f) else 0

theorem Model120.dominant (H : Model120 N F D M μ) (e : J × Bool ≃ V × Fin d)
    (hR : 0 < R) (hr : 2*R ≤ radius117 d M)
    {S : Finset (C → C → ℝ)} (ha : ∀ u ∈ S, allowed120 N u)
    (hs : ∀ x ∈ shell120 N, ∃ u ∈ S, cost120 N F d M u x < -(M/20)) :
    shellMean120 V J N M R μ ≤ prefactor120 N d * decay120 (Fintype.card V) M R *
      ∑ u ∈ S, √(Fintype.card V:ℝ) ^ Fintype.card (reps118 N) *
        returnMass119 V N (tilt119 μ (Y120 d M R u)) := by
  have hp : 0 ≤ prefactor120 N d * decay120 (Fintype.card V) M R :=
    (mul_pos (exp_pos _) (exp_pos _)).le
  unfold shellMean120 returnMass119
  simp only [mul_sum]
  rw [sum_comm (s:=S)]
  refine sum_le_sum fun f _ => ?_
  have h0 (u : C → C → ℝ) := (iid_law118 (tilted119 H.law (Y120 d M R u)).1).nn f
  have hi (u : C → C → ℝ) (_ : u ∈ S) : 0 ≤ prefactor120 N d *
      decay120 (Fintype.card V) M R * (√(Fintype.card V:ℝ) ^ Fintype.card (reps118 N) *
      (if returns118 N f then iid118 (tilt119 μ (Y120 d M R u)) f else 0)) := by
    apply mul_nonneg hp
    exact mul_nonneg (by positivity) (ite_nonneg (h0 u) le_rfl)
  split
  rename_i hf
  · rcases ((iid_law118 H.law).nn f).eq_or_lt with hz | hz
    · rw [←hz,zero_mul]
      exact sum_nonneg hi
    have hv : ∀ v i, (f v).2 i ∈ N (f v).1 := by
      intro v
      apply H.legal
      exact (H.law.nn _).lt_of_ne fun hh => hz.ne' (prod_eq_zero (mem_univ v) hh.symm)
    have hre := (rev_iff118 H.dp H.symm H.loop f hv).mpr hf.1
    obtain ⟨u,hu,ht⟩ := hs _ (normal_mem120 H.dp H.symm H.card H.mp H.size
      f hv hre hR hf.2.1 hf.2.2)
    refine le_trans ?_ (single_le_sum hi hu)
    rw [ite_eq_left hf.1]
    exact H.point e (ha u hu) hR hr f hv hre hf.2.2 ht
  exact sum_nonneg hi

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Model120.dominant
