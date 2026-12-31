module
public import Geometry45
public import Stable45

@[expose] public section

/-! # Many short lists at children whose terminal predictions hold

At the centre z use no parent, encoded as z. The second experiment
updates all retained branches. No conditioning on the predictions is
needed. Each success is determined on its own branch, and the success
probability is bounded even for a branch whose prediction failed.
-/
noncomputable section
open scoped Classical
open Real Finset
open PaperB Independent44 Shape45 Geometry45 Cutoff45 Groups45
open Rare44 (ind ind_pos ind_neg)
namespace Gamma45
set_option maxHeartbeats 1200000

/-- A binomial tail estimate at the threshold of the local calculation. -/
theorem choose_le {n h : ℕ} {ℓ : ℝ} (hl : 10^36 ≤ ℓ)
    (hn : (n : ℝ) ≤ exp ℓ) (hh : exp ℓ / (10 * ℓ^3) ≤ (h : ℝ)) :
    (n.choose h : ℝ) * exp (-ℓ / 10^6)^h ≤ exp (-(exp ℓ / (40 * 10^6 * ℓ^2))) := by
  have hp : 0 < ℓ := by linarith
  let t := -ℓ / (2 * 10^6)
  have ht : t < 0 := by unfold t; linarith
  have htiny := Loss44.tiny (y:=t/2) hl (by unfold t; linarith)
  have hsmall : 40 * 10^6 * ℓ^2 * exp t ≤ 1 := by
    have hs := pow_le_pow_left₀ (by positivity) htiny 2
    rw [mul_pow, ← exp_nat_mul, show (↑(2:ℕ) : ℝ) * (t / 2) = t by norm_num; ring] at hs
    linarith
  have hbin : (n.choose h : ℝ) * exp t ^ h ≤ exp ((n:ℝ)*exp t) := by
    by_cases hle : h ≤ n
    · calc
        _ ≤ (exp t + 1)^n := by
          rw [add_pow]
          have hle' := single_le_sum
            (f:=fun j : ℕ => exp t ^ j * (1:ℝ) ^ (n-j) * (n.choose j : ℝ))
            (s:=range (n+1)) (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hle))
          simpa only [one_pow, mul_one, one_mul, mul_comm] using hle'
        _ ≤ exp (exp t)^n :=
          pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _
        _ = _ := (exp_nat_mul _ _).symm
    · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hle)]
      simp [(exp_pos _).le]
  have hm : (n:ℝ) * exp t ≤ exp ℓ / (40 * 10^6 * ℓ^2) := by
    rw [le_div_iff₀ (by positivity)]
    have h₁ := mul_le_mul_of_nonneg_left hsmall (show (0:ℝ) ≤ n by positivity)
    linarith only [h₁,hn]
  have hneg : ↑h * t ≤ -(2 * (exp ℓ / (40 * 10^6 * ℓ^2))) := by
    refine (mul_le_mul_of_nonpos_right hh ht.le).trans ?_
    unfold t
    apply le_of_eq
    field_simp
    ring
  rw [show -ℓ / (10:ℝ)^6 = t+t by unfold t; ring, exp_add, mul_pow, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hbin (by positivity : 0 ≤ exp t ^ h)).trans ?_
  rw [← exp_nat_mul, ← exp_add]
  exact exp_le_exp.mpr (by linarith)

theorem price_le {ℓ : ℝ} (hl : 10^36 ≤ ℓ) :
    exp (-(exp ℓ / (40 * 10^6 * ℓ^2))) ≤ exp (-(exp ℓ / ℓ^10)) := by
  have hp : 0 < ℓ := by linarith
  refine exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_left (exp_pos _).le (by positivity) ?_))
  have hs : 40 * 10^6 ≤ ℓ^8 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) (by linarith : (10:ℝ) ≤ ℓ) 8
    linarith
  linarith [mul_le_mul_of_nonneg_right hs (sq_nonneg ℓ)]


variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
  (L : V → Finset C) (ℓ : ℝ)

/-- Bound on a single branch, frozen at its initial prediction. -/
theorem single {A : Finset V} (D : ↥A → Finset V) (s : LState G L) (j : ↥A) :
    Rare44.mass (fun t : Child L (lim ℓ) D s j =>
      ((act L t.1 j.1).card : ℝ) ≤ 30 / 100 * ℓ ∧ EndPass L ℓ (D j) s j.1) /
      (Fintype.card (Child L (lim ℓ) D s j) : ℝ) ≤ exp (-ℓ / 10^6) := by
  by_cases h : EndPass L ℓ (D j) s j.1
  · unfold EndPass at h
    have e := h
    rw [child_hit L (lim ℓ) D s j] at e
    refine le_trans (le_of_eq ?_) e
    rw [Rare44.mass, sum_div]
    refine sum_congr rfl fun t _ => ?_
    have h' : EndPass L ℓ (D j) s j.1 := h
    simp only [h', and_true, μ, div_eq_inv_mul]
  · simp only [h, and_false, Rare44.mass, ind_neg (by simp : ¬False), sum_const_zero,
      zero_div, (exp_pos _).le]

/-- Every selected child that is both short and passing succeeded on
    its own branch. No assumption on the set of passing children is needed. -/
theorem branch_tail {A : Finset V} (D : ↥A → Finset V) (s : LState G L)
    (hu : Indep G (univ.biUnion D))
    (hd : Pairwise fun j k => Disjoint (D j) (D k))
    (hn : ∀ j : ↥A, j.1 ∉ univ.biUnion D ∧
      ∀ v ∈ G.nb j.1, v ∈ univ.biUnion D → v ∈ D j)
    (h : ℕ) :
    (experiment L (univ.biUnion D) (lim ℓ)).hit
      (Fibre44.atLeast (fun j : ↥A => fun t =>
        ((act L t j.1).card : ℝ) ≤ 30 / 100 * ℓ ∧ EndPass L ℓ (D j) t j.1) h) s ≤
        (A.card.choose h : ℝ) * exp (-ℓ / 10^6)^h := by
  let e := branches L (lim ℓ) D s hu hd
  let B := fun j (t : Child L (lim ℓ) D s j) =>
    ((act L t.1 j.1).card : ℝ) ≤ 30 / 100 * ℓ ∧ EndPass L ℓ (D j) s j.1
  refine Fibre44.atLeast_tail (lab L (univ.biUnion D) (lim ℓ)) s e _ B ?_
    _ (exp_pos _).le (single L ℓ D s) h A.card (le_of_eq (Fintype.card_coe _))
  intro j t
  have hs : D j ⊆ univ.biUnion D := child_subset D j
  have hf := Stable45.end_stable L ℓ hu hs (hn j).1 (hn j).2 t.2
  have ha : assemble L (lim ℓ) D s hu (e t) = t.1 :=
    congrArg Subtype.val (e.symm_apply_apply t)
  have hact := act_eq_child L (lim ℓ) D s hu hd (e t) j j.1 (hn j).2
  rw [ha] at hact
  unfold B
  rw [hact, hf]

/-- The second redraw uses every retained child of the indicated direction. -/
def sites (G : Network V) (x : V) (u : V × V) : Finset V :=
  univ.biUnion (fun j : ↥(I G u.1 u.2 x) => Y G u.1 j.1)

omit [Fintype V] in
theorem sites_eq (G : Network V) (x : V) (u : V × V) :
    sites G x u = U G u.1 u.2 x := by
  ext v
  simp only [sites, U, mem_biUnion, mem_univ, true_and]
  exact ⟨fun ⟨j,hj⟩ => ⟨j.1,j.2,hj⟩, fun ⟨j,hj,hv⟩ => ⟨⟨j,hj⟩,hv⟩⟩

def event (x : V) (u : V × V) (h₀ : ℝ) (t : LState G L) : Prop :=
  h₀ ≤ (((Cdir G x u).filter (fun w =>
    ((act L t w.1).card : ℝ) ≤ 30 / 100 * ℓ ∧
       EndPass L ℓ (S G w.1 w.2 x) t w.1)).card : ℝ)

omit [Fintype V] in
theorem card_attach_filter (A : Finset V) (P : V → Prop) [DecidablePred P] :
    (A.filter P).card = (univ.filter (fun j : ↥A => P j.1)).card := by
  rw [← attach_eq_univ, filter_attach, card_map, card_attach]

theorem event_eq (x : V) (u : V × V) (h₀ : ℝ) (t : LState G L) :
    event L ℓ x u h₀ t ↔
      Fibre44.atLeast (fun j : ↥(I G u.1 u.2 x) => fun a =>
        ((act L a j.1).card : ℝ) ≤ 30 / 100 * ℓ ∧ EndPass L ℓ (Y G u.1 j.1) a j.1)
        ⌈h₀⌉₊ t := by
  unfold event Fibre44.atLeast
  rw [Geometry45.count, card_attach_filter, Nat.ceil_le]
  have he (j : ↥(I G u.1 u.2 x)) : S G j.1 u.1 x = Y G u.1 j.1 := S_child_eq G j.2
  simp only [he]

theorem binomial (x : V) (u : V × V) (h₀ : ℝ) (s : LState G L) :
    (experiment L (sites G x u) (lim ℓ)).hit (event L ℓ x u h₀) s ≤
      ((I G u.1 u.2 x).card.choose ⌈h₀⌉₊ : ℝ) * exp (-ℓ / 10^6)^⌈h₀⌉₊ := by
  have hi : I G u.1 u.2 x ⊆ I G u.1 u.2 x := Subset.rfl
  obtain ⟨hu, hd, hn, -⟩ := branch_data G hi
  rw [show event L ℓ x u h₀ =
      Fibre44.atLeast (fun j : ↥(I G u.1 u.2 x) => fun a =>
        ((act L a j.1).card : ℝ) ≤ 30 / 100 * ℓ ∧ EndPass L ℓ (Y G u.1 j.1) a j.1)
        ⌈h₀⌉₊ from funext fun t => propext (event_eq L ℓ x u h₀ t)]
  exact branch_tail L ℓ _ s hu hd hn _

/-- The number of retained children need only be bounded by the degree parameter. -/
theorem tail (x : V) (u : V × V) (h₀ : ℝ) (s : LState G L)
    (hl : 10^36 ≤ ℓ) (hd : ((G.nb u.1).card : ℝ) ≤ exp ℓ)
    (hh : exp ℓ / (10 * ℓ^3) ≤ h₀) :
    (experiment L (sites G x u) (lim ℓ)).hit (event L ℓ x u h₀) s ≤
      exp (-(exp ℓ / (40 * 10^6 * ℓ^2))) := by
  have hc : (I G u.1 u.2 x).card ≤ (G.nb u.1).card :=
    card_le_card (fun _ hj => I_mem G hj)
  exact (binomial L ℓ x u h₀ s).trans
    (choose_le hl ((Nat.cast_le.mpr hc).trans hd) (hh.trans (Nat.le_ceil _)))

theorem rare (x : V) (u : V × V) (h₀ : ℝ) (s : LState G L)
    (hl : 10^36 ≤ ℓ) (hd : ((G.nb u.1).card : ℝ) ≤ exp ℓ)
    (hh : exp ℓ / (10 * ℓ^3) ≤ h₀) :
    (experiment L (sites G x u) (lim ℓ)).hit (event L ℓ x u h₀) s ≤
      exp (-(exp ℓ / ℓ^10)) :=
  (tail L ℓ x u h₀ s hl hd hh).trans (price_le hl)

/-- For the deterministic recursion it is enough that every direction
    counted by the supplied test really is short and passes. -/
theorem centre (x : V) (u : V × V) (h₀ : ℝ) (s : LState G L)
    (hl : 10^36 ≤ ℓ) (hd : ((G.nb u.1).card : ℝ) ≤ exp ℓ)
    (hh : exp ℓ / (10 * ℓ^3) ≤ h₀)
    (T : Levels44.Levels (LState G L) (V × V))
    (F : LState G L → (V × V) → Prop)
    (hC : T.C u = Cdir G x u)
    (hF : ∀ t w, w ∈ T.C u → F t w → ((act L t w.1).card : ℝ) ≤ 30 / 100 * ℓ)
    (hR : ∀ t w, w ∈ T.C u → T.R t 5 w → EndPass L ℓ (S G w.1 w.2 x) t w.1) :
    (experiment L (sites G x u) (lim ℓ)).hit
      (fun t => T.A 4 t F h₀ u) s ≤ exp (-(exp ℓ / ℓ^10)) := by
  refine le_trans (Marked44.hit_mono _ (fun t ht => ?_) s) (rare L ℓ x u h₀ s hl hd hh)
  unfold event
  refine le_trans ht (Nat.cast_le.mpr (card_le_card ?_))
  intro w hw
  obtain ⟨hw,hs,hr⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨hC ▸ hw, hF t w hw hs, hR t w hw hr⟩

end Gamma45
#print axioms Gamma45.binomial
#print axioms Gamma45.tail
#print axioms Gamma45.rare
#print axioms Gamma45.centre
