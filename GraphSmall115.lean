module
public import GraphBound115
public import GraphDecay115

@[expose] public section

/-! Balance restriction and the strictly negative rate, on the actual
uniform simple regular graph and along all admissible vertex counts. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {d q m : ℕ}
open Filter

theorem graph_outside_limit115 (hq : 3 ≤ q) (hd : q-1 ≤ d) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n : ℕ => exp (-(n:ℝ) * Draw84.rate d q) *
      frozenMass115 (Fin n) d q (away115 ε)) (evenSizes115 d) (nhds 0) := by
  have hh : (3:ℝ) ≤ q := by exact_mod_cast hq
  have hr : 0 < 1-1/(q:ℝ) :=
    sub_pos.mpr ((div_lt_iff₀ (by linarith only [hh] : (0:ℝ) < q)).mpr (by linarith only [hh]))
  have hp : 0 < d := by omega
  have hδ : 0 < (d:ℝ)/(2*(1-1/(q:ℝ)))*ε^2 := by positivity
  refine graph_decay115 (a:=q) (d:=d) (evenSizes115.le _) hδ
    (Eventually.of_forall (fun _ => graphMean_nn115 _ _)) ?_
  filter_upwards [evenSizes115.room d] with n hn
  obtain ⟨hn,m,hm⟩ := hn
  have ht := graph_off115 (V:=Fin n) (m:=m) (by rwa [Fintype.card_fin])
    (by rwa [Fintype.card_fin]) hq hd he.le
  simpa only [Fintype.card_fin] using ht

theorem graph_negative_mean115 (hq : 3 ≤ q) (hd : q-1 ≤ d)
    (hs : Draw84.rate d q < 0) :
    Tendsto (fun n : ℕ => graphMean115 d (frozen115 (V:=Fin n) (q:=q)))
      (evenSizes115 d) (nhds 0) := by
  let W := fun n : ℕ => graphMean115 d (frozen115 (V:=Fin n) (q:=q))
  have hb : ∀ᶠ n in evenSizes115 d, exp (-4*(d:ℝ)^2) * W n ≤
      penalty115 q d n * exp ((n:ℝ)*(0 - -Draw84.rate d q)) := by
    filter_upwards [evenSizes115.room d] with n hn
    obtain ⟨hn,m,hm⟩ := hn
    have ht := graph_first115 (V:=Fin n) (m:=m) (by rwa [Fintype.card_fin])
      (by rwa [Fintype.card_fin]) hq hd
    simpa only [W,Fintype.card_fin,zero_sub,neg_neg] using ht
  have ht := graph_decay115 (evenSizes115.le _) (neg_pos.mpr hs)
    (Eventually.of_forall (fun _ => graphMean_nn115 _ _)) hb
  simpa only [W,mul_zero,exp_zero,one_mul] using ht

def anyFrozen115 (d q n : ℕ) :=
  EnsembleY50.uniform d (fun G : Network (Fin n) => ∃ c : Fin n → Fin q, frozen115 G c)

theorem graph_negative115 (hq : 3 ≤ q) (hd : q-1 ≤ d) (hs : Draw84.rate d q < 0) :
    Tendsto (anyFrozen115 d q) (evenSizes115 d) (nhds 0) := by
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (graph_negative_mean115 hq hd hs)
    (Eventually.of_forall fun _ => uniform_nn115 _ _)
    (Eventually.of_forall fun _ => exists_le_mean115 _ _)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.graph_outside_limit115
#print axioms PaperB.Overlap107.graph_negative_mean115
#print axioms PaperB.Overlap107.graph_negative115
