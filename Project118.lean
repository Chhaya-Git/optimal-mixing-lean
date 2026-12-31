module
public import Difference118
public import Independent118

@[expose] public section

/-! The normalized central mean is a tilted return expectation for independent samples. Only the differences of opposite counts are required to vanish. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {V C J : Type} [Fintype V] [Fintype C] [Fintype J] {d : ℕ}
  {E : C → (Fin d → C) → Prop} {μ : marked118 C d → ℝ} {W M R : ℝ}
  {N : C → Finset C}

def returns118 (N : C → Finset C) (f : V → marked118 C d) :=
  ∀ b, (∑ v, increment118 N (f v) b) = 0

def localMean118 (V J : Type) [Fintype V] [Fintype J] (N : C → Finset C)
    (M : ℝ) (μ : marked118 C d → ℝ) :=
  ∑ f : V → marked118 C d, if returns118 N f ∧
      close117 N M (centre115 f) (words115 f) (window117 (Fintype.card V)) then
    iid118 μ f * (M^Fintype.card J * weight118 J N f) else 0

theorem projected118 [Nonempty V] (e : J × Bool ≃ V × Fin d)
    (hd : 0 < d) (hs : ∀ i j, j ∈ N i ↔ i ∈ N j) (hn : ∀ i, i ∉ N i)
    (hl : ∀ a z, E a z → ∀ i, z i ∈ N a)
    (H : Experiment118 E μ W) (hM : 0 < M) (he : log W - d/2*log M = R)
    (T : Finset (V → marked118 C d))
    (ht : ∀ f, f ∈ T ↔ (∀ v, E (f v).1 (f v).2) ∧
      close117 N M (centre115 f) (words115 f) (window117 (Fintype.card V))) :
    exp (-(Fintype.card V:ℝ)*R) * central118 J N T = localMean118 V J N M μ := by
  unfold central118 localMean118

  rw [← Fintype.sum_ite_mem (T.filter rev115) (weight118 J N),mul_sum]
  refine sum_congr rfl fun f _ => ?_
  have hmul : iid118 μ f * (M ^ Fintype.card J * weight118 J N f) =
      exp (-(Fintype.card V:ℝ)*R) * weight118 J N f *
        (if ∀ v, E (f v).1 (f v).2 then (1:ℝ) else 0) := by
    rw [←scale118 e H.pos hM he,←H.iid f]
    ring
  rw [hmul]
  by_cases hv : ∀ v, E (f v).1 (f v).2
  · have hrev : rev115 f ↔ returns118 N f := rev_iff118 hd hs hn f
      (fun v => hl _ _ (hv v))
    simp [ht,hv,hrev,and_comm,mul_ite]
  simp [hv,ht]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.projected118
