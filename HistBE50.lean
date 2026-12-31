module
public import Few50Replay

@[expose] public section

/-! Finite label histograms, rotations of positions and their fibers. -/
noncomputable section
open scoped Classical
open Finset Real
namespace HistBE50
set_option maxHeartbeats 1700000
variable {X Y I J : Type*} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {g : X → I} {f : I → ℕ} {n d m s t : ℕ}

def freq (g : X → I) (i : I) := (univ.filter fun x => g x = i).card

def slice (X : Type*) [Fintype X] (f : I → ℕ) := (univ : Finset (X → I)).filter (fun g => freq g = f)

omit [Fintype I] in
lemma sum (g : X → I) (i : I) :
    freq g i = ∑ x : X, if g x = i then 1 else 0 := by simp [freq]

omit [Fintype I] in
lemma cast (g : X → I) (i : I) :
    (freq g i : ℝ) = ∑ x : X, if g x = i then 1 else 0 := by
  rw [sum_boole]
  rfl

lemma total (g : X → I) : ∑ i, freq g i = Fintype.card X := by
  simp only [sum]
  rw [sum_comm]
  simp

lemma mem : g ∈ slice X f ↔ freq g = f := by simp [slice]

omit [Fintype I] in
lemma perm (e : X ≃ Y) (g : Y → I) : freq (g ∘ e) = freq g := by
  funext i
  rw [sum,sum]
  exact Equiv.sum_comp e (fun y => if g y = i then (1:ℕ) else 0)

omit [Fintype I] in
lemma orbit (g : X → I) (h : Y → I) (eq : freq g = freq h) :
    ∃ e : X ≃ Y, h ∘ e = g := by
  have ee (i : I) : Fintype.card {x // g x = i} = Fintype.card {y // h y = i} := by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    exact congrFun eq i
  let E := fun i => Fintype.equivOfCardEq (ee i)
  refine ⟨(Equiv.sigmaFiberEquiv g).symm.trans
    ((Equiv.sigmaCongrRight E).trans (Equiv.sigmaFiberEquiv h)),?_⟩
  funext x
  exact (E (g x) ⟨x,rfl⟩).2

lemma prod (g : X → I) (p : I → ℝ) : ∏ x, p (g x) = ∏ i, p i ^ freq g i := by
  rw [← prod_fiberwise univ g (fun x => p (g x))]
  refine prod_congr rfl fun i _ => ?_
  have h : ∀ x ∈ univ.filter (fun x => g x = i), p (g x) = p i :=
    fun _ hx => by rw [(mem_filter.mp hx).2]
  rw [prod_congr rfl h,prod_const]
  rfl

lemma collect (g : X → I) (p : I → ℝ) : ∑ x, p (g x) = ∑ i, freq g i * p i := by
  rw [← sum_fiberwise univ g (fun x => p (g x))]
  refine sum_congr rfl fun i _ => ?_
  have h : ∀ x ∈ univ.filter (fun x => g x = i), p (g x) = p i :=
    fun _ hx => by rw [(mem_filter.mp hx).2]
  rw [sum_congr rfl h,sum_const,nsmul_eq_mul]
  rfl

omit [Fintype I] in
lemma stubs (g : X → I) (d : ℕ) :
    freq (g ∘ (Prod.fst : X × Fin d → X)) = fun i => freq g i*d := by
  funext i
  rw [sum,sum,Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : g x = i <;> simp [h]

end HistBE50
#print axioms HistBE50.orbit
