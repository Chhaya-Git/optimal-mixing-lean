module
public import Long50

@[expose] public section

/-! A large incoming probability for a colour makes it unlikely
that a child can take that colour after redrawing its neighbours. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Frame45 Independent44 Rare44
open AtomBudget50 RootFlow50 Long50
namespace Usage50
set_option maxHeartbeats 2100000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
    {A : Finset V} {x v y : V} {ℓ K R : ℝ}

def z (R ℓ : ℝ) (s : LState G L) (i : C) (y : V) :=
  if (G.nb y).Nonempty ∧ ¬small R ℓ s y then (Branch50.draw s y).p i else 0

lemma bounds (R ℓ : ℝ) (s : LState G L) (i : C) (y : V) :
    0 ≤ z R ℓ s i y ∧ z R ℓ s i y ≤ (Branch50.draw s y).p i := by
  unfold z
  split_ifs
  · exact ⟨(Branch50.draw s y).pos i,le_rfl⟩
  exact ⟨le_rfl,(Branch50.draw s y).pos i⟩

lemma capped (hR : 1 ≤ R) (hℓ : 0 < ℓ) (s : LState G L) (i : C) (y : V) :
    z R ℓ s i y ≤ R / ℓ := by
  unfold z
  split_ifs with h
  · exact (Atom50.list_cap s y i).trans (le_of_not_gt h.2)
  positivity

lemma miss (A : Finset V) (s : LState G L) (i : C) (R ℓ : ℝ) :
    Coupon.miss (Marked44.qs L 0 A s) i ≤ exp (-(∑ y ∈ A, z R ℓ s i y)) := by
  have he : Coupon.miss (Marked44.qs L 0 A s) i =
      ∏ y ∈ A, (1 - (Branch50.draw s y).p i) := by
    rw [Coupon.miss,Marked44.qs,List.map_map,← List.prod_toFinset _ A.nodup_toList,
      A.toList_toFinset]
    rfl
  rw [he,← sum_neg_distrib,Real.exp_sum]
  refine prod_le_prod₀ (fun y _ => sub_nonneg.mpr ((Branch50.draw s y).le i)) (fun y _ => ?_)
  exact (show 1 - (Branch50.draw s y).p i ≤ -(z R ℓ s i y) + 1 by
    linarith only [(bounds R ℓ s i y).2]).trans (Real.add_one_le_exp _)

lemma avoid (s : LState G L) (hy : y ∈ Shape45.I G v v x) (i : C) (R ℓ : ℝ) :
    (output s y v).p i ≤ exp (-(∑ j ∈ Shape45.Y G v y, z R ℓ s i j)) := by
  rw [prob]
  have he (t : LState G L) : (Branch50.draw t y).p i ≤ ind (i ∈ act L t y) := by
    by_cases h : i ∈ act L t y
    · rw [ind_pos h]; exact (Branch50.draw t y).le i
    rw [ind_neg h,Branch50.draw,Draw44.unif_p,ite_eq_right (by rw [Atom50.eff0]; exact h)]
  let A := Shape45.Y G v y
  let X := experiment (G:=G) L A 0
  refine (Copy50.mono X he s).trans ?_
  change X.hit (fun t => i ∈ act L t y) s ≤ _
  unfold X A
  rw [Marked44.hit_mem_act L 0 (Shape45.Y_indep G hy) (erase_subset _ _)]
  refine le_trans ?_ (miss (Shape45.Y G v y) s i R ℓ)
  unfold Marked44.Xm
  split_ifs
  · exact le_rfl
  exact (Coupon.bounds _ _).1

def low (G : Network V) (ℓ : ℝ) (p : V → ℝ) (y : V) := (∑ j ∈ G.nb y, p j) < 4*log ℓ

theorem atom (hℓ : 10^36 ≤ ℓ) (s : LState G L) (hy : y ∈ Shape45.I G v v x)
    (i : C) (h : ¬low G ℓ (z R ℓ s i) y) : (output s y v).p i ≤ 1 / ℓ^2 := by
  have hp : 0 < ℓ := by linarith
  have hl : 1 ≤ log ℓ := (Real.le_log_iff_exp_le hp).mpr (by linarith [Real.exp_one_lt_d9])
  have hm : v ∈ G.nb y := (G.sym v y).mp (Shape45.I_mem G hy)
  have h1 : 4*log ℓ ≤ ∑ j ∈ G.nb y, z R ℓ s i j := le_of_not_gt h
  rw [← add_sum_erase _ _ hm] at h1
  have h2 : z R ℓ s i v ≤ 1 := (bounds _ _ _ _ _).2.trans ((Branch50.draw s v).le i)
  refine (avoid s hy i R ℓ).trans ?_
  have he : 1/ℓ^2 = exp (-(2*log ℓ)) := by
    rw [exp_neg,← one_div, two_mul,exp_add,exp_log hp,sq]
  rw [he,exp_le_exp]
  unfold Shape45.Y
  linarith only [h1,h2,hl]

end Usage50
#print axioms Usage50.avoid
#print axioms Usage50.atom
