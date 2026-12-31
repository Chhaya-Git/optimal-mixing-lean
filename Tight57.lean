module
public import Graph56

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Next57
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}


open Local56 Independent44 Lift52
open Star53 (act)
variable {C : Type*} {G N : Network V} {S : V → Finset C}
    {i : C} {t : LState G S} {x y : V} {b z : ℝ} {s r : Space i t}
    {F : Space i t → V → ℝ}

def loss (N : Network V) (a : V → ℝ) (A : V → Prop) (e : V → V → ℝ) :=
  edges N (fun x y => a x * (1 + if A y then k N a A y else 0) * e x y ^ 2)

lemma tighter (N : Network V) {a : V → ℝ} (ha : ∀ x, 0 < a x) (haz : ∀ x, a x ≤ z^2)
    (hz : 0 < z) (hz' : z ≤ 1) (A : V → Prop) (f : V → ℝ)
    (e : V → V → ℝ) (he : ∀ x y, y ∈ N.nb x → ¬A x → e x y = 0)
    (hf : ∀ x, ¬A x → f x = 0) :
    edges N (Star53.prod a (fun x y => f x - e x y)) ≤
      edges N (Star53.prod a (fun x _ => f x)) + z*(loss N a A e + energy a f) := by
  let e' := fun x y => if A y then e x y else 0
  have he' : ∀ x y, y ∈ N.nb x → ¬ A x → e' x y = 0 :=
    fun x y h w => by simp [e',he x y h w]
  apply le_trans _ ((cross N ha haz hz hz' A f e' he').trans _)
  · refine cmp fun x y h => ?_
    unfold Star53.prod
    by_cases u : A x
    · by_cases v : A y
      · simp [e',u,v]
      simp [e',v,hf y v,he y x ((N.sym _ _).mp h) v]
    simp [e',u,hf x u,he x y h u]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hz.le)
  refine cmp fun x y _ => ?_
  by_cases u : A y
  · simp [e',u]
  simp [e',u]
  have := ha x
  positivity

end Next57
