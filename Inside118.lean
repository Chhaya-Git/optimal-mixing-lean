module
public import Auto118

@[expose] public section

/-! The central window automatically enforces strict individual balance for both colourings. The minimum size is uniform over the labelled vertex sets. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter
variable {q d : ℕ} {ε : ℝ}

theorem inside118 (hq : 3 ≤ q) (hd : 0 < d) (he : 0 < ε) :
    ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [Nonempty V], n₀ ≤ Fintype.card V →
      (∀ f ∈ singleSet115 V d q (oneBall117 d q (window117 (Fintype.card V))),
        ∀ i, |(singleData115 f).1 i - 1/(q:ℝ)| < ε) ∧
      (∀ f ∈ pairedSet115 V d q (twoBall117 d q (window117 (Fintype.card V))),
        (∀ i, |(∑ j, (pairedData115 f).1 i j) - 1/(q:ℝ)| < ε) ∧
        (∀ j, |(∑ i, (pairedData115 f).1 i j) - 1/(q:ℝ)| < ε)) := by
  have hp : 0 < (q:ℝ) := Nat.cast_pos.mpr (by omega)
  have hD : 0 < (q:ℝ)-1 := by
    have ht : (3:ℝ) ≤ q := by exact_mod_cast hq
    linarith only [ht]
  have h₁ := window_tendsto117.const_mul ((q:ℝ)-1)
  have h₂ := (window_tendsto117.const_mul (((q:ℝ)-1)^2)).const_mul (q:ℝ)
  simp only [mul_zero] at h₁ h₂
  obtain ⟨n₀,hn⟩ := eventually_atTop.1 ((h₁.eventually (gt_mem_nhds he)).and
    (h₂.eventually (gt_mem_nhds he)))
  refine ⟨n₀,?_⟩
  intro V _ _ hV
  obtain ⟨ha,hb⟩ := hn _ hV
  constructor
  · intro f hf i
    obtain ⟨_,hv,hc⟩ := mem_filter.mp hf
    exact (centre_auto118 (f:=f) hd hp hD (one_degree117 hq)
      (fun v j => (one_mem117 _ _).mpr ((hv v).1 j)) hc i).trans_lt ha
  intro f hf
  obtain ⟨_,hv,hc⟩ := mem_filter.mp hf
  have ht := centre_auto118 (f:=f) hd (pow_pos hp 2) (pow_pos hD 2) (two_degree117 hq)
    (fun v j => (two_mem117 _ _).mpr ((hv v).1 j)) hc
  exact ⟨fun i => (line_auto118 hq (x:=fun j => centre115 f (i,j)) (fun j => ht (i,j))).trans_lt hb,
    fun j => (line_auto118 hq (x:=fun i => centre115 f (i,j)) (fun i => ht (i,j))).trans_lt hb⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.inside118
