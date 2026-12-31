module
public import SignedPoint101

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Redraw93.Signed101
open Finset Real Independent44 Rare44 Redraw48 Penalty87
set_option maxHeartbeats 900000

variable {V : Type*} [Fintype V] {G : Network V} {U : Finset V} {x : V}
    {d q : ℕ} {σ : G.State (Fin q)} {a : ↥(Pins50.lists G U σ x)}

theorem size_le {C : Type*} [Fintype C] {σ : G.State C} {a : ↥(Pins50.lists G U σ x)} (s : Space G U σ x a) (v : V) :
    size G none (masks s) (colour s) v ≤
      (act (Moves49.mark (Pins50.free G U) (Pins50.lists G U σ) x a) s v).card := by
  let D := actual G none (masks s) (colour s)
  have he : Admissible G none (masks s) (colour s) := adm s
  rw [← actual_size]
  by_cases hv : v ∈ U ∧ v ≠ x
  · let L := Moves49.mark (Pins50.free G U) (Pins50.lists G U σ) x a
    refine le_trans (b:=((act L s v).image some).card) (card_le_card ?_) card_image_le
    intro z hz
    obtain ⟨hm,hn,hp⟩ := (he.list (nonblank s v) z).mp hz
    cases z with
    | none => exact (hn rfl).elim
    | some j =>
      refine mem_image.mpr ⟨j,mem_filter.mpr ⟨?_,?_⟩,rfl⟩
      · have hbase : j ∈ Pins50.lists G U σ v := by
          rw [Pins50.lists,ite_eq_left hv.1]
          refine mem_filter.mpr ⟨mem_univ _,?_⟩
          intro y hy hu hj
          exact hp y hy (by rw [value,ite_eq_right hu,hj])
        rw [masks,ite_eq_left hv] at hm
        unfold L Moves49.mark
        split
        · rename_i h
          rw [ite_eq_left h] at hm
          exact mem_erase.mpr ⟨fun hj => (mem_erase.mp hm).1 (congrArg some hj),hbase⟩
        exact hbase
      intro y hy hj
      have hu := ((Pins50.edge G U v y).mp hy).2
      exact hp y hu.2 (by rw [value,ite_eq_left hu.1,hj])
  have hsub : D.legal v ⊆ {colour s v} := by
    intro z hz
    have h := ((he.list (nonblank s v) z).mp hz).1
    rwa [masks,ite_eq_right hv] at h
  exact (card_le_card hsub).trans (by
    rw [card_singleton]
    exact card_pos.mpr ⟨_,mem_act_self _ _ _⟩)

private theorem switch (e e' : DecidableEq (Option (Fin q))) (v : V)
    (s : Space G U σ x a) :
    @size V (Option (Fin q)) _ e G none (masks s) (colour s) v =
      @size V (Option (Fin q)) _ e' G none (masks s) (colour s) v := by
  rw [Subsingleton.elim e e']

theorem start [Nonempty V] (h : graphReady d 100 choiceB G)
    (hr : ∀ v, (G.nb v).card = d) (hd : 1 < d)
    (hL : 10^36 ≤ log (d:ℝ)) (hl : 2 ≤ log (d:ℝ))
    (hbig : 10^10*(1+2*choiceB) ≤ log (log d))
    (hq : eligible d (log d) q) (hu : ObserveU50.Classes G (log d))
    (hz : ((insert x (Uᶜ ∪ G.nb x)).card:ℝ) ≤ Fintype.card V/((d:ℝ)*(log d)^10))
    (s : Space G U σ x a) (ht : errors hl s < tolerance (Fintype.card V) d (log d)) :
    GridD50.start (cutoff100 (log d)) s := by
  have ha (v : V) (hv : v ∉ insert x (Uᶜ ∪ G.nb x)) : masks s v = univ := by
    simp only [mem_insert,mem_union,mem_compl,not_or,not_not] at hv
    rw [masks,ite_eq_left (And.intro hv.2.1 hv.1),ite_eq_right
      (fun hh => hv.2.2 (Pins50.sub G U _ hh))]
  have hb := point h hr hd hL hl hbig hq hu s _ hz ha ht
  exact le_trans (mass_mono fun y hy => lt_of_le_of_lt ((switch _ _ y s).le.trans (size_le s y)) hy)
    (le_of_not_gt hb)

end PaperB.Redraw93.Signed101
#print axioms PaperB.Redraw93.Signed101.size_le
#print axioms PaperB.Redraw93.Signed101.start
