module
public import First148
public import Sign148
public import Main115

@[expose] public section

/-! The negative first moment excludes feasibility, and the negative isolated rate also handles two colours. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter EnsembleY50 SlotsBF50 GraphBM50
variable {d n q m : ℕ}

theorem infeasible148 (hd : 0 < d) (hq : 2 ≤ q) (hr : allRate148 d q < 0) :
    Tendsto (fun n => uniform d (fun G : Network (Fin n) => feasible140 G q))
      (evenSizes115 d) (nhds 0) := by
  have h := all_decay148 (r:=0) hd hq hr
  simp only [mul_zero,exp_zero,one_mul] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => uniform_nn115 _ _) (fun n => ?_)
  refine le_trans ?_ (exists_le_mean115 d (fun (G : Network (Fin n)) (f : Fin n → Fin q) =>
    G.proper f))
  apply umono135
  rintro G ⟨c,hc⟩
  exact ⟨c,hc⟩

theorem two_rate148 (hd : 0 < d) : Draw84.rate d 2 = allRate148 d 2 := by
  rw [rate135 (by decide : 2 ≤ 2)]
  have hp : Results110.coverFraction d 2 = 1 := by
    have : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
    let e : {f : Fin d → Fin 1 // Function.Surjective f} ≃ (Fin d → Fin 1) :=
      Equiv.subtypeUnivEquiv fun f i => ⟨⟨0,hd⟩,Subsingleton.elim _ _⟩
    change (Fintype.card {f : Fin d → Fin 1 // Function.Surjective f} : ℝ) /
      Fintype.card (Fin d → Fin 1) = 1
    rw [Fintype.card_congr e,div_self (by positivity)]
  rw [hp,log_one,add_zero]
  rfl

theorem negative148 (hq : 2 ≤ q) (h : d < q-1 ∨ Draw84.rate d q < 0) :
    Tendsto (anyFrozen115 d q) (evenSizes115 d) (nhds 0) := by
  rcases lt_or_ge d (q-1) with hd|hd
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [evenSizes115.room d] with n hn
    have hi : 0 < n := by have := hn.1; omega
    have : Nonempty (Fin n) := ⟨⟨0,hi⟩⟩
    exact (no_frozen_uniform115 (Fin n) hd).symm
  rcases eq_or_lt_of_le hq with hq|hq
  · subst q
    have hp : 0 < d := by omega
    have hs := h.resolve_left hd.not_gt
    rw [two_rate148 hp] at hs
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (infeasible148 hp le_rfl hs) (fun _ => uniform_nn115 _ _) (fun _ => ?_)
    apply umono135
    rintro G ⟨c,hc⟩
    exact ⟨⟨c,hc.proper⟩⟩
  exact no_frozen_limit115 hq h

end PaperB.Overlap107
#print axioms PaperB.Overlap107.infeasible148
#print axioms PaperB.Overlap107.two_rate148
#print axioms PaperB.Overlap107.negative148
