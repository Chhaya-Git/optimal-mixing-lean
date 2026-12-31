module
public import PairT50

@[expose] public section

/-! A read-two inequality for an arbitrary family of functions
of independent bits. The initial values of unexposed coordinates
are fixed throughout. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44
namespace FinnerT50
set_option maxHeartbeats 1100000
variable {E I V C : Type*} {p a b M R : ℝ}

open BitsT50

def skip (e : E) (f : Bits E → ℝ) :=
  ∀ s t : Bits E, (∀ k, k ≠ e → s k = t k) → f s = f t

def Two (A : Finset I) (l : List E) (f : I → Bits E → ℝ) :=
  ∀ e ∈ l, ∃ i j : I, ∀ k ∈ A, k ≠ i → k ≠ j → skip e (f k)

def rms (p : ℝ) (e : E) (f : Bits E → ℝ) (s : Bits E) :=
  √(step p e (fun t => (f t)^2) s)

variable {f : I → Bits E → ℝ} {A : Finset I} {l : List E} {e : E}
  (hp : 0 ≤ p) (hp' : p ≤ 1)

lemma preserve (p : ℝ) (h : Two A (e::l) f) : Two A l (fun i => rms p e (f i)) := by
  intro k hk
  obtain ⟨i,j,he⟩ := h k (List.mem_cons_of_mem _ hk)
  refine ⟨i,j,fun b hb hi hj s t heq => ?_⟩
  have hx (a : Bool) : f b (set s e a) = f b (set t e a) := by
    refine he b hb hi hj _ _ fun z hz => ?_
    simp only [BitsT50.set,heq z hz]
  simp only [rms,step,hx]

include hp hp'

lemma sq (e : E) (f : Bits E → ℝ) (s : Bits E) :
    (rms p e f s)^2 = step p e (fun t => (f t)^2) s :=
  Real.sq_sqrt (add_nonneg (mul_nonneg hp (sq_nonneg _))
    (mul_nonneg (sub_nonneg.mpr hp') (sq_nonneg _)))

lemma local_bound (h : Two A (e::l) f) (s : Bits E) :
    step p e (fun t => ∏ i ∈ A, f i t) s ≤ ∏ i ∈ A, rms p e (f i) s := by
  obtain ⟨i,j,he⟩ := h e (by simp)
  apply le_of_sq_le_sq _ (prod_nonneg fun _ _ => Real.sqrt_nonneg _)
  rw [← prod_pow]
  change _ ≤ ∏ i ∈ A, (rms p e (f i) s)^2
  simp_rw [FinnerT50.sq hp hp']
  exact PairT50.two (A:=A) (i:=i) (j:=j)
    (x:=fun k => f k (set s e true)) (y:=fun k => f k (set s e false)) hp hp'
    (fun k hk hi hj => he k hk hi hj _ _ fun z hz => by simp [BitsT50.set,hz])

theorem joint (h : Two A l f) (hf : ∀ i ∈ A, ∀ s, 0 ≤ f i s) (s : Bits E) :
    (mean p l (fun t => ∏ i ∈ A, f i t) s)^2 ≤
      ∏ i ∈ A, mean p l (fun t => (f i t)^2) s := by
  induction l generalizing f with
  | nil => simp [mean,prod_pow]
  | cons e l ih =>
    have hn := nn hp hp' (fun t => prod_nonneg fun i hi => hf i hi t) (e::l) s
    have hm := mono hp hp' (local_bound hp hp' h) l s
    refine (pow_le_pow_left₀ hn hm 2).trans ?_
    have hj := ih (preserve p h) (fun _ _ _ => Real.sqrt_nonneg _)
    simp_rw [sq hp hp'] at hj
    exact hj

end FinnerT50
#print axioms FinnerT50.joint
