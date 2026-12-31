module
public import Mixture50

@[expose] public section

/-! The experiment at one root has an exact representation by
independent coupon draws. The draw for a child is its colour after
redrawing its own children and then the child itself. -/
noncomputable section
open scoped Classical
open Finset Real Rare44 Clipped44
open PaperB Independent44 Groups45 Root44 Draw44 Mixture50
namespace Branch50
set_option maxHeartbeats 2100000
variable {V C : Type*} [Fintype V] [Fintype C]
    {G : Network V} {L : V → Finset C} {A : Finset V} {v : V}

def draw (t : LState G L) (j : V) :=
  Draw44.unif (eff L 0 t j) (eff_nonempty L 0 t j)

lemma same_draw (t s : LState G L) (j : V) (h : act L t j = act L s j) :
    draw t j = draw s j := by
  have e : eff L 0 t j = eff L 0 s j := by simp [eff,skip,h]
  unfold draw
  congr 1

def order (A : Finset V) := (univ : Finset ↥A).toList

omit [Fintype V] in
lemma order_ok (A : Finset V) : (order A).Nodup := nodup_toList _

omit [Fintype V] in
lemma order_set (A : Finset V) : ((order A).map Subtype.val).toFinset = A := by
  ext j
  simp [order]

lemma first (hA : Indep G A) (hv : A ⊆ G.nb v) (t : LState G L) (ℓ : ℝ) :
    expect (experiment L A 0) (fun s => ind (Frame45.short L ℓ s v)) t =
      Coupon.run (Coupon.small (30/100 * ℓ)) ((order A).map fun j : ↥A => draw t j.1)
        (rootSet L 0 A t v) := by
  change (experiment L A 0).hit (fun s => ((act L s v).card:ℝ) ≤ 30/100 * ℓ) t = _
  rw [hit_act_eq L 0 hA hv, hit_small_run L 0 hA t ((order A).map Subtype.val)
    ((order_ok A).map Subtype.val_injective) (order_set A),List.map_map]
  rfl

variable (D : ↥A → Finset V) (s : LState G L)

def choice (j : ↥A) (a : Child L 0 D s j) : Coupon.Draw C := draw a.1 j

def averaged (j : ↥A) : Coupon.Draw C :=
  mix (μ L 0 D s j) (μ_nonneg L 0 D s j) (μ_sum L 0 D s j) (choice D s j)

lemma atom (j : ↥A) (i : C) :
    (averaged D s j).p i =
      expect (experiment L (D j) 0) (fun t => (draw t j).p i) s :=
  (child_expect L 0 D s j (fun t => (draw t j).p i)).symm

theorem branches (hA : Indep G A) (hv : A ⊆ G.nb v)
    (hu : Indep G (univ.biUnion D)) (hd : Pairwise fun j k => Disjoint (D j) (D k))
    (hj : ∀ j : ↥A, ∀ y ∈ G.nb j.1, y ∈ univ.biUnion D → y ∈ D j)
    (ho : ∀ y ∈ univ.biUnion D, y ∉ G.nb v) (ℓ : ℝ) :
    expect (experiment L (univ.biUnion D) 0)
      (expect (experiment L A 0) (fun t => ind (Frame45.short L ℓ t v))) s =
    Coupon.run (Coupon.small (30/100 * ℓ)) ((order A).map (averaged D s))
      (rootSet L 0 A s v) := by
  rw [expect_product L 0 D s hu hd]
  refine Eq.trans ?_ (average (μ L 0 D s) (μ_nonneg L 0 D s) (μ_sum L 0 D s) (choice D s)
    (Coupon.small (30/100 * ℓ)) (order A) (order_ok A) (rootSet L 0 A s v))
  unfold Clipped44.mean
  refine sum_congr rfl fun ω _ => congrArg (_ * ·) ?_
  let t := assemble L 0 D s hu ω
  have he (j : ↥A) : draw t j = choice D s j (ω j) :=
    same_draw t (ω j).1 _ (act_eq_child L 0 D s hu hd ω j j (hj j))
  have he' : rootSet L 0 A t v = rootSet L 0 A s v := by
    ext i
    simp only [mem_rootSet,skips,skip,Nat.not_lt_zero,filter_false,notMem_empty,
      IsEmpty.forall_iff,implies_true,and_true]
    refine and_congr_right fun _ => forall_congr' fun y => forall_congr' fun hy => ?_
    rw [show t.1.val y = s.1.val y from assemble_off L 0 D s hu ω
      (fun h => ho y h (mem_sdiff.mp hy).1)]
  rw [first hA hv t,he']
  unfold atoms
  simp_rw [he]

end Branch50
#print axioms Branch50.atom
#print axioms Branch50.branches
