module
public import Ratio67

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Vacant67
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open Independent44 Lift52 Local56
variable {C : Type*} {G : Network V} {S : V → Finset C}
    {i : C} {t : LState G S} {x y : V} {b : ℝ} {s r : Space i t} {E T : Finset V}

def Tree (G : Network V) (x : V) := ∀ y ∈ G.nb x, ∀ z ∈ G.nb y, z ∉ G.nb x

def single (b : ℝ) (y : V) (s : Space i t) :=
  avg (mass b i t) (Local56.ext {y}) (occ y) s

lemma singleton (hb : 0 < b) (y : V) (s : Space i t) :
    single b y s = chance b y s := by
  have hf : Fixed {y} ∅ y s := by
    intro r hr _
    have e (z : V) (h : z ∈ G.nb y) : z ∈ r.val ↔ z ∈ s.val :=
      out.mp hr z (by simp only [mem_singleton]; rintro rfl;exact G.loopless _ h)
    exact and_congr_right fun _ => forall_congr' fun z =>
      forall_congr' fun h => not_congr (e z h)
  have v := step hb (mem_singleton_self y) (notMem_empty y) hf
  rw [insert_empty_eq,complement hb,blank hb,mul_one] at v
  unfold single
  linarith

lemma free_leaf (hg : Tree G x) (hv : x ∉ s.val) (hx : x ∈ T) (hy : y ∈ G.nb x) :
    Fixed (ball G x) T y s := by
  intro r hr ht
  have e (z : V) (h : z ∈ G.nb y) : z ∈ r.val ↔ z ∈ s.val := by
    by_cases he : z = x
    · subst z; simp only [disjoint_left.mp ht hx,hv]
    exact out.mp hr z (fun hz => (mem_insert.mp hz).elim he (hg y hy z h))
  exact and_congr_right fun _ => forall_congr' fun z =>
    forall_congr' fun h => not_congr (e z h)

theorem leaves (hb : 0 < b) (hg : Tree G x) (hv : x ∉ s.val) (hT : T ⊆ G.nb x) :
    prob b (ball G x) (insert x T) s =
      (∏ y ∈ T, (1-single b y s)) * (1-Local56.P b x s) := by
  induction T using Finset.induction_on with
  | empty => rw [insert_empty_eq,complement hb,prod_empty,one_mul];rfl
  | @insert y T hy ih =>
    have hg' := hT (mem_insert_self _ _)
    have h : y ∉ insert x T := by
      intro e
      rcases mem_insert.mp e with e|e
      · subst y; exact G.loopless _ hg'
      exact hy e
    rw [insert_comm,step hb (show y ∈ ball G x from mem_insert_of_mem hg') h
      (free_leaf hg hv (mem_insert_self _ _) hg'),←singleton hb,
      ih (fun z hz => hT (mem_insert_of_mem hz)),prod_insert hy,mul_assoc]

lemma centre (hb : 0 < b) (hx : x ∈ domain t i) (s : Space i t) :
    Local56.P b x s = Star53.act b t x * prob b (ball G x) (ball G x) s := by
  have h : (A x : Space i t → ℝ) = clear (ball G x) := by
    funext j
    simp [A,available,hx,clear,ball,disjoint_left]
  exact (birth hb (mem_insert_self x (G.nb x)) s).trans (by rw [h];rfl)

theorem product (hb : 0 < b) (hg : Tree G x) (hv : x ∉ s.val) (hx : x ∈ domain t i) :
    Local56.P b x s = Star53.act b t x * (∏ y ∈ G.nb x, (1-single b y s)) *
      (1-Local56.P b x s) := by
  exact (centre hb hx s).trans
    (by rw [mul_assoc]; exact congrArg _ (leaves hb hg hv (Subset.refl _)))
#print axioms product

end Vacant67
