module
public import Switch69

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

variable {K u' : ℝ}
def oneStar (d b : ℝ) (j : Space i t) :=
  average d fun x => Local56.P b x j

theorem drift_lower [Nonempty V] (hd : 0 < d) (hb : 0 < b) (hl : 0 ≤ L)
    (ha : ∀ x, Star53.act b t x ≤ L) (hc : (D.card:ℝ) ≤ K)
    (hq : oneStar d b s ≤ u') (hs : u < level d b s)
    (hw : d/(Fintype.card V:ℝ)*(W+K*L)+2*u' ≤ u) :
    W ≤ drift b (univ \ D) s := by
  let f := fun x => single b x s - 2 * Local56.P b x s
  have h : ∑ x ∈ D, f x ≤ K*L := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hc hl)
    rw [← nsmul_eq_mul,←sum_const]
    refine sum_le_sum fun x _ => ?_
    have p : 0 ≤ Local56.P b x s :=
      (bounded hb (ha x) (mem_insert_self x (G.nb x)) s).1
    exact (sub_le_self _ (by positivity)).trans
      (bounded hb (ha x) (mem_singleton_self x) s).2
  have e : ∑ x, f x = (∑ x, single b x s) - 2 * ∑ x, Local56.P b x s := by
    unfold f;rw [sum_sub_distrib,mul_sum]
  have g : W+K*L ≤ ∑ x, f x := by
    rw [e]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < d/(Fintype.card V:ℝ))
    rw [mul_sub,mul_left_comm _ (2:ℝ)]
    unfold level average at hs
    unfold oneStar average at hq
    linarith only [hw,hs,hq]
  rw [← sum_sdiff (subset_univ D)] at g
  change W ≤ ∑ x ∈ univ \ D, f x
  linarith only [h,g]

def omitSet (G : Network V) (U : Finset V) (w : V) := U ∪ halo G (ball G w)
omit [Fintype V] in
lemma omit_card (hr : ∀ y, ((ball G y).card:ℝ) ≤ R) (w : V) :
    ((omitSet G U w).card:ℝ) ≤ U.card+R*R := by
  have hr' : 0 ≤ R := le_trans (by positivity) (hr w)
  refine (Nat.cast_le.mpr (card_union_le U (halo G (ball G w)))).trans ?_
  rw [Nat.cast_add]
  exact add_le_add le_rfl ((halo_card hr (ball G w)).trans
    (mul_le_mul_of_nonneg_right (hr w) hr'))

omit [Fintype V] in
lemma far_from (h : x ∉ omitSet G U w) : Disjoint (ball G x) (ball G w) := by
  refine disjoint_left.mpr fun y hx hy => h (mem_union_right _ (mem_biUnion.mpr ⟨y,hy,?_⟩))
  rcases mem_insert.mp hx with rfl|he
  · exact mem_insert_self _ _
  exact mem_insert_of_mem ((G.sym _ _).mp he)

#print axioms drift_lower

end Mean69
