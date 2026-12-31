module
public import SignedBridge101

@[expose] public section

/-! The pair estimate for the exact sparse redraw used in the counting
argument. The mark remains immovable, even if it has several legal colours
in the cut graph. -/
noncomputable section
open scoped Classical
namespace PaperB.Redraw93.Signed101
open Finset Independent44 Rare44 Redraw48
set_option maxHeartbeats 2000000

variable {V C : Type*} [Fintype V] [Fintype C]
    {G : Network V} {U : Finset V} {σ : G.State C} {x : V}
    {a : ↥(Pins50.lists G U σ x)} {s t : Space G U σ x a} {ℓ : ℝ} {d : ℕ}

def sparse (hl : 2 ≤ ℓ) (v : V) (s t : Space G U σ x a) :=
  kernel (fun A => partialRule G none A hl) (Shape45.S G v v v) s t

def before (P : Test V C) (s : Space G U σ x a) : ℝ :=
  ((active (colour s) none).filter (P (masks s) (colour s))).card

def after (hl : 2 ≤ ℓ) (P : Test V C) (s : Space G U σ x a) :=
  (actual G none (masks s) (colour s)).after G hl (active (colour s) none) (P (masks s))

theorem before_eq (P : Test V C) (s : Space G U σ x a) :
    before P s = seen100 (obs P) s := by
  rw [before,active_all,← mass_eq_card]
  rfl

theorem predict_sparse (hl : 2 ≤ ℓ) (P : Test V C) (i : V) (s : Space G U σ x a) :
    ∑ t, sparse hl i s t * obs P i t =
      (actual G none (masks s) (colour s)).kernel G hl i
        (fun z => ind (P (masks s) z i)) :=
  prediction (fun A => partialRule G none A hl) _ (Shape45.S_indep G i i i) P i s

theorem after_eq (hl : 2 ≤ ℓ) (P : Test V C) (s : Space G U σ x a) :
    after hl P s = predicted100 (sparse hl) (obs P) s := by
  rw [after,active_all]
  exact sum_congr rfl fun v _ => (predict_sparse hl P v s).symm

theorem after_nn (hl : 2 ≤ ℓ) (P : Test V C) (s : Space G U σ x a) :
    0 ≤ after hl P s :=
  sum_nonneg fun _ _ => (kernel_ind _ _ _ _ _).1

theorem sparse_local (hl : 2 ≤ ℓ) (P : Test V C) (hp : ∀ A, LocalEvent G (P A))
    (v : V) (s t : Space G U σ x a) (hk : 0 < sparse hl v s t)
    (i : V) (hi : i ∉ near G 3 v) :
    obs P i s = obs P i t ∧
      ∑ u, sparse hl i s u * obs P i u = ∑ u, sparse hl i t u * obs P i u := by
  have he : fixed s t := kernel_fixed _ _ hk
  have h₂ (y : V) (hy : y ∈ near G 2 i) : colour s y = colour t y := by
    refine kernel_colour _ _ hk y ?_
    exact fun hn => disjoint_left.mp (far_disjoint (k:=2) hi)
      (Shape45.S_sub G v v v hn) hy
  have h₁ : agrees G (colour s) (colour t) i := by
    apply close_agree
    intro y hy
    apply h₂
    rw [show 2=1+1 by rfl,near_succ]
    exact mem_union_left _ hy
  have hu := propext (hp (masks t) i (colour s) (colour t) h₁)
  rw [predict_sparse,predict_sparse,obs,obs,he.masks_eq,hu]
  have hr := residual_local none (masks t) hl (hp (masks t)) h₂
  rw [residual,residual,hu] at hr
  exact ⟨rfl,by linarith only [hr]⟩

theorem sparse_bound (hr : ∀ v, (G.nb v).card = d)
    (hl : 2 ≤ ℓ) (P : Test V C) (hp : ∀ A, LocalEvent G (P A))
    (F : Space G U σ x a → ℝ) :
    ∑ s, F s ^ 2 * relative (before P s) (after hl P s) ≤
      8 * (d:ℝ) * CostU50.cost x F + 2 * ((d:ℝ)+1)^3 * normSq F := by
  simp_rw [before_eq, after_eq]
  refine charge (fun A => partialRule G none A hl) (fun v => Shape45.S G v v v)
    (fun v => Shape45.S_indep G v v v) ?_ P (by positivity) (near G 3) ?_
    (sparse_local hl P hp) F
  · intro y
    rw [Nat.cast_le, ← hr y]
    exact card_le_card fun v hv => (G.sym v y).mp
      (Shape45.S_sub G v v v (mem_filter.mp hv).2)
  intro v
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast near_size hr 3 v)
    (by norm_num)

def movement (G : Network V) : Test V C := fun A => canChange G none A

def small (G : Network V) (b : ℝ) : Test V C := fun A => short G none A b

theorem movement_bound (hr : ∀ v, (G.nb v).card = d) (hl : 2 ≤ ℓ)
    (F : Space G U σ x a → ℝ) :
    ∑ s, F s ^ 2 * relative (before (movement G) s) (after hl (movement G) s) ≤
      8 * (d:ℝ) * CostU50.cost x F + 2 * ((d:ℝ)+1)^3 * normSq F :=
  sparse_bound hr hl _ (fun A => local_change G none A) F

theorem small_bound (hr : ∀ v, (G.nb v).card = d) (hl : 2 ≤ ℓ)
    (b : ℝ) (F : Space G U σ x a → ℝ) :
    ∑ s, F s ^ 2 * relative (before (small G b) s) (after hl (small G b) s) ≤
      8 * (d:ℝ) * CostU50.cost x F + 2 * ((d:ℝ)+1)^3 * normSq F :=
  sparse_bound hr hl _ (fun A => local_size G none A b) F

end PaperB.Redraw93.Signed101
#print axioms PaperB.Redraw93.Signed101.sparse_local
#print axioms PaperB.Redraw93.Signed101.sparse_bound
#print axioms PaperB.Redraw93.Signed101.movement_bound
#print axioms PaperB.Redraw93.Signed101.small_bound
