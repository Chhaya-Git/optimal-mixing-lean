module
public import Marginal67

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

variable {d u w : ℝ}
def average (d : ℝ) (f : V → ℝ) := d / (Fintype.card V : ℝ) * ∑ y, f y
def excess (G : Network V) (u : ℝ) (f : V → ℝ) :=
  univ.filter fun x => u < ∑ y ∈ G.nb x, f y

theorem rare [Nonempty V] (h : Centred45.residual G d) (hd : 0 < d) (hl : 0 ≤ L)
    (f : V → ℝ) (hf : ∀ x, 0 ≤ f x) (hu : ∀ x, f x ≤ L)
    (hm : average d f ≤ u) (hw : 0 < w) :
    ((excess G (u+w) f).card : ℝ) ≤ 100 * L * u * Fintype.card V / w^2 := by
  have j (x : V) (hx : x ∈ excess G (u+w) f) :
      w^2 ≤ ((∑ y ∈ G.nb x, f y) - average d f)^2 :=
    pow_le_pow_left₀ hw.le (by linarith only [(mem_filter.mp hx).2,hm]) 2
  have hn : 0 < (Fintype.card V:ℝ) := by positivity
  have hs : d * ∑ x, f x ≤ u * Fintype.card V := by
    rwa [average,div_mul_eq_mul_div,div_le_iff₀ hn] at hm
  rw [le_div_iff₀ (by positivity),← nsmul_eq_mul,←sum_const]
  refine (sum_le_sum j).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun v _ _ => sq_nonneg _)).trans ((h f).trans ?_))
  calc
    100*d*∑ x, f x^2 ≤ 100*d*∑ x, L*f x :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => by
        rw [sq];exact mul_le_mul_of_nonneg_right (hu x) (hf x)) (by positivity)
    _ = 100*L*(d*∑ x, f x) := by rw [← mul_sum];ring
    _ ≤ 100*L*(u*Fintype.card V) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

open Free45
variable {X : Finset V} {t' : LState (cut G X) S}
lemma small_row (hb : 0 < b) (ha : ∀ v, Star53.act b t' v ≤ L)
    {j : Space i t'} (hv : x ∉ excess G u (fun y => single b y j)) :
    row b x j ≤ u := by
  have hs : (cut G X).nb x ⊆ G.nb x := fun y hy => ((mem_cut G).mp hy).2.2
  refine (sum_le_sum_of_subset_of_nonneg hs
    (fun y _ _ => (bounded hb (ha y) (mem_singleton_self y) j).1)).trans ?_
  exact le_of_not_gt fun he => hv (mem_filter.mpr ⟨mem_univ _,he⟩)
#print axioms rare

end Vacant67
