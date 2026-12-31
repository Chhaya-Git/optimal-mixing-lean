module
public import Zero69

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Mean69
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open Independent44 Lift52 Local56
variable {C : Type*} {G : Network V} {S : V → Finset C}
    {i : C} {t : LState G S} {x y : V} {b : ℝ} {s r : Space i t}
open Vacant67 Rows55
open Next57 (fill base)
variable {U : Finset V}
open Next57
variable {D : Finset V} {w : V} {F : Space i t → V → ℝ}
    {R δ W : ℝ}
open Raise58
variable {N : Network V} {B : Space i t → Prop} {φ : Space i t → ℝ} {A : V → Finset V}
open Smooth68
variable {d u H J₀ : ℝ}

open Free45
variable {X I : Finset V} {t' : LState (cut G X) S} {j : Space i t'}
variable {ℓ T p r₀ u' a v : ℝ}

theorem one_bound [Nonempty V] (h : Miss G d L v a)
    (hd : 0 < d) (hb : 0 < b) (hl : 0 ≤ L) (hm : L < 1)
    (ha : ∀ x, Star53.act b t' x ≤ L)
    (he : v + d/(Fintype.card V:ℝ)*(X.card*L) ≤ u)
    (hs : u < level d b j)
    (h₁ : d/(Fintype.card V:ℝ)*(L*a+((X.card:ℝ)+(tr G).card)*L) ≤ u') :
    oneStar d b j ≤ u' := by
  let f := fun x => single b x j
  let y := zero X f
  let g := fun x => exp (-∑ z ∈ G.nb x, y z)
  have hf (x : V) : 0 ≤ f x ∧ f x ≤ L :=
    bounded hb (ha x) (mem_singleton_self x) j
  have hy (x : V) : 0 ≤ y x ∧ y x ≤ L := by
    unfold y zero; split
    · exact ⟨le_rfl,hl⟩
    exact hf x
  have q := exceptions (fun x => (hf x).2) (fun x => (hy x).1)
    (X:=X) (fun x hx => (ite_eq_right hx).symm.le)
  have w : v ≤ average d y := by
    have he' := mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ d/(Fintype.card V:ℝ))
    change u < average d f at hs
    unfold average at hs ⊢
    rw [mul_add] at he'
    linarith only [he,hs,he']
  have e : ∑ x, g x ≤ a := h y (fun x => (hy x).1) (fun x => (hy x).2) w
  have p := exceptions (f:=fun x => Local56.P b x j) (g:=fun x => L*g x)
    (fun x => (bounded hb (ha x) (mem_insert_self x ((cut G X).nb x)) j).2)
    (fun _ => mul_nonneg hl (exp_pos _).le)
    (X:=X ∪ tr G) (by
      intro x hx
      unfold g y f
      rw [zero_row (fun h => hx (mem_union_left _ h))]
      exact Vacant67.upper hb hm ha (healthy (fun h => hx (mem_union_right _ h)) _) j)
  rw [← mul_sum] at p
  have ec : (((X ∪ tr G).card):ℝ) ≤ (X.card:ℝ)+(tr G).card := by
    exact_mod_cast card_union_le X (tr G)
  exact le_trans (mul_le_mul_of_nonneg_left
    (p.trans (add_le_add (mul_le_mul_of_nonneg_left e hl)
      (mul_le_mul_of_nonneg_right ec hl))) (by positivity)) h₁
#print axioms one_bound

end Mean69
