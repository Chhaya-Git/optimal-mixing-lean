module
public import Neighbour94
public import Move94

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Rare44

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    {G : Network V} {s t : V → C} {x : V} {ℓ : ℝ}

/-- The observed event at each centre is determined by the colours
at the centre and its neighbours. -/
def LocalEvent (G : Network V) (P : (V → C) → V → Prop) :=
  ∀ x s t, agrees G s t x → (P s x ↔ P t x)

def residual (G : Network V) (blank : C) (A : V → Finset C) (hl : 2 ≤ ℓ)
    (P : (V → C) → V → Prop) (x : V) (s : V → C) : ℝ :=
  ind (P s x) - (actual G blank A s).kernel G hl x (fun t => ind (P t x))

theorem bound_residual (G : Network V) (blank : C) (A : V → Finset C) (hl : 2 ≤ ℓ)
    (P : (V → C) → V → Prop) (x : V) (s : V → C) :
    |residual G blank A hl P x s| ≤ 1 := by
  obtain ⟨h₀,h₁⟩ := kernel_ind (actual G blank A s) G hl x (fun t => P t x)
  have hb : 0 ≤ ind (P s x) ∧ ind (P s x) ≤ 1 := by unfold ind; split <;> norm_num
  unfold residual
  exact abs_le.mpr ⟨by linarith,by linarith⟩

omit [Fintype V] [Fintype C] [DecidableEq C] in
theorem close_agree (h : ∀ y ∈ near G 1 x, s y = t y) :
    agrees G s t x := by
  refine ⟨h x (near_self _ _ _),?_⟩
  intro y hy
  exact h y (near_step hy 0 (near_self G 0 y))

theorem residual_local (blank : C) (A : V → Finset C) (hl : 2 ≤ ℓ)
    {P : (V → C) → V → Prop} (hp : LocalEvent G P)
    (h : ∀ y ∈ near G 2 x, s y = t y) :
    residual G blank A hl P x s = residual G blank A hl P x t := by
  have h₁ : ∀ y ∈ near G 1 x, s y = t y := by
    intro y hy
    apply h
    rw [show 2 = 1+1 by rfl,near_succ]
    exact mem_union_left _ hy
  have hh (y : V) (hy : y ∈ G.nb x) : agrees G s t y :=
    close_agree (fun z hz => h z (near_step hy 1 hz))
  have he : retained G (flexible G blank A s) x = retained G (flexible G blank A t) x := by
    ext y
    simp only [retained,mem_inter]
    exact and_congr_right fun hy =>
      (hh y (Shape45.S_sub G x x x hy)).flex blank A
  rw [residual,residual,propext (hp x s t (close_agree h₁)),Lists.kernel,Lists.kernel,he]
  apply congrArg (fun z : ℝ => ind (P t x) - z)
  refine avg_congr _ _ _ (near G 1 x) ?_ _ ?_ _ _ h₁
  · intro a b hab
    rw [propext (hp x a b (close_agree hab))]
  · intro y hy i
    exact (hh y (retained_sub _ _ _ (mem_toList.mp hy))).draw blank A hl i

end PaperB.Redraw93
#print axioms PaperB.Redraw93.residual_local
#print axioms PaperB.Redraw93.bound_residual
