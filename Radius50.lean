module
public import Forecast50

@[expose] public section

/-! A prediction made by redrawing an independent set within radius
r depends only on the input through radius r+1, provided the test
depends only on the colours through radius r. -/
noncomputable section
open scoped Classical
open Finset Real Rare44 Fibre44 Redraw48
open PaperB Independent44 Locality45
open Draw44 (expect)
namespace Radius50
set_option maxHeartbeats 1800000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
    {A : Finset V} {v y : V} {s t : LState G L} {m r : ℕ}

def same (v : V) (r : ℕ) (s t : LState G L) := ∀ y, reach G r v y → s.1.val y = t.1.val y

def nearby (v : V) (r : ℕ) (f : LState G L → ℝ) :=
  ∀ s t, same v r s t → f s = f t

omit [Fintype C] in
lemma act_same (h : same v (r+1) s t) (hy : reach G r v y) : act L s y = act L t y := by
  ext c
  simp only [act,mem_filter]
  refine and_congr_right fun _ => forall_congr' fun z => forall_congr' fun hz => ?_
  rw [h z (step hy ((G.sym _ _).mp hz))]

omit [Fintype C] in
lemma eff_same (h : same v (r+1) s t) (hy : reach G r v y) : eff L m s y = eff L m t y := by
  unfold eff skip
  rw [act_same h hy, h _ (mono (Nat.le_succ _) hy)]

lemma local_redraw (hA : Indep G A) (hs : ∀ y ∈ A, reach G r v y)
    {f : LState G L → ℝ} (hf : nearby v r f) (m : ℕ) :
    nearby v (r+1) (expect (experiment L A m) f) := by
  intro s t h
  let E (y : ↥A) : ↥(eff L m s y.1) ≃ ↥(eff L m t y.1) := {
    toFun := fun c => ⟨c.1,by rw [← eff_same h (hs y y.2)]; exact c.2⟩
    invFun := fun c => ⟨c.1,by rw [eff_same h (hs y y.2)]; exact c.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  let e := (fibreEquiv L m hA s).trans ((Equiv.piCongrRight E).trans (fibreEquiv L m hA t).symm)
  unfold experiment
  rw [Groups45.uniform_expect,Groups45.uniform_expect,Fintype.card_congr e]
  refine Fintype.sum_equiv e _ _ (fun a => congrArg (_ * ·) (hf _ _ ?_))
  intro y hy
  by_cases ha : y ∈ A
  · change a.1.1.val y = glueFun L m t ((Equiv.piCongrRight E) (fibreEquiv L m hA s a)) y
    rw [glueFun_on L m t _ ha]
    rfl
  exact (((lab_eq_iff L hA m s _).mp a.2).1 y ha).trans
    ((h y (mono (Nat.le_succ _) hy)).trans (((lab_eq_iff L hA m t _).mp (e a).2).1 y ha).symm)

omit [Fintype C] in
lemma short (ℓ : ℝ) (v : V) : nearby (G:=G) v 1 (fun s => ind (Frame45.short L ℓ s v)) := by
  intro s t h
  simp only [Frame45.short]
  rw [act_same (r:=0) h ((reach_zero _ _ _).mpr rfl)]

theorem two (ℓ : ℝ) (v x : V) : nearby (G:=G) v 3
    (Forecast50.pair (lab L (Shape45.I G v v x) 0) (lab L (Shape45.U G v v x) 0)
      (fun s => Frame45.short L ℓ s v)) := by
  refine local_redraw (Shape45.U_indep G v v x) (fun _ => sites) ?_ 0
  refine local_redraw (Shape45.I_indep G v v x) ?_ (short ℓ v) 0
  exact fun y hy => step ((reach_zero _ _ _).mpr rfl) ((G.sym _ _).mp (Shape45.I_mem G hy))

end Radius50
#print axioms Radius50.local_redraw
#print axioms Radius50.two
