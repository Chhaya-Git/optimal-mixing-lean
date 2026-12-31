module
public import System128

@[expose] public section

/-! Count port specifications by the number of different vertices they use. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {A : Type} [Fintype A] {n d k : ℕ}

def sites128 (x : system128 A (Fin n) d) := univ.image (fun i => (x i).1)

theorem free128 (s : Finset (system128 A (Fin n) d))
    (hs : ∀ x ∈ s, (sites128 x).card = k) :
    s.card ≤ n^k * (k*d^2)^(Fintype.card A) := by
  let F := fun y : (Fin k → Fin n) × system128 A (Fin k) d =>
    fun i => (y.1 (y.2 i).1,(y.2 i).2)
  have hi : s ⊆ univ.image F := by
    intro x hx
    let e := (sites128 x).equivFinOfCardEq (hs x hx)
    let u := fun i : A => (⟨(x i).1,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩ : sites128 x)
    refine mem_image.mpr ⟨(fun j => (e.symm j).1,fun i => (e (u i),(x i).2)),mem_univ _,?_⟩
    funext i
    simp [F,u]
  refine (card_le_card hi).trans (card_image_le.trans ?_)
  simp only [card_univ,Fintype.card_prod,system128,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_bool,le_refl]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.free128
