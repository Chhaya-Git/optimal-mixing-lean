module
public import Inside118
public import Main117

@[expose] public section

/-! Exact central sums and a monotone comparison between arbitrary restrictions and their tails. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {V J C : Type} [Fintype V] [Fintype J] [Fintype C] {q d : ℕ}

def central118 (J : Type) [Fintype J] (N : C → Finset C) (T : Finset (V → C × (Fin d → C))) :=
  ∑ f ∈ T.filter rev115, weight118 J N f

omit [Fintype J] in
theorem diff118 (e : J × Bool ≃ V × Fin d)
    (S T U : Finset (V → C × (Fin d → C))) (hs : S ⊆ T)
    (hu : ∀ f ∈ T, f ∉ S → f ∈ U) :
    0 ≤ pairMean115 e T - pairMean115 e S ∧
    pairMean115 e T - pairMean115 e S ≤ pairMean115 e U := by
  have he : pairMean115 e T - pairMean115 e S = pairMean115 e (T \ S) := by
    rw [pairMean_eq115,pairMean_eq115,pairMean_eq115,sum_sdiff_eq_sub hs]
  rw [he]
  refine ⟨pairMean_nn115 _ _,?_⟩
  rw [pairMean_eq115,pairMean_eq115]
  apply sum_le_sum_of_subset_of_nonneg
  · exact fun f hf => hu f (mem_sdiff.mp hf).1 (mem_sdiff.mp hf).2
  intro f _ _
  unfold shuffle115
  positivity

theorem single_central118 [Nonempty V] (e : J × Bool ≃ V × Fin d) (hd : 0 < d)
    (U : Set (OneData114 d q)) :
    pairMean115 e (singleSet115 V d q U) =
      central118 J oneN117 (singleSet115 V d q U) :=
  factor_mean118 e hd one_sym117 (fun i hi => (one_mem117 i i).mp hi rfl) _
    (fun _ hf v i => (one_mem117 _ _).mpr (((mem_filter.mp hf).2.1 v).1 i))

theorem paired_central118 [Nonempty V] (e : J × Bool ≃ V × Fin d) (hd : 0 < d)
    (U : Set (Data114 d q)) :
    pairMean115 e (pairedSet115 V d q U) =
      central118 J twoN117 (pairedSet115 V d q U) :=
  factor_mean118 e hd two_sym117 (fun i hi => ((two_mem117 i i).mp hi).1 rfl) _
    (fun _ hf v i => (two_mem117 _ _).mpr (((mem_filter.mp hf).2.1 v).1 i))

end PaperB.Overlap107
#print axioms PaperB.Overlap107.diff118
#print axioms PaperB.Overlap107.single_central118
#print axioms PaperB.Overlap107.paired_central118
