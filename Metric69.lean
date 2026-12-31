module
public import Graph68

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

def halo (G : Network V) (E : Finset V) := E.biUnion (ball G)
omit [Fintype V] in
lemma halo_card (hr : ∀ y, ((ball G y).card:ℝ) ≤ R) (E : Finset V) :
    ((halo G E).card:ℝ) ≤ E.card*R := by
  refine (Nat.cast_le.mpr (card_biUnion_le)).trans ?_
  rw [Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun y _ => hr y

lemma unaffected (hb : 0 < b) {E : Finset V}
    (h : Local56.ext E s = Local56.ext E r) (hx : x ∉ halo G E) :
    single b x s = single b x r := by
  have e (y : V) (hy : y ∈ G.nb x) : y ∈ s.val ↔ y ∈ r.val :=
    out.mp h _ (fun h' => hx (mem_biUnion.mpr ⟨y,h',mem_insert_of_mem ((G.sym _ _).mp hy)⟩))
  have p : possible x s ↔ possible x r := and_congr_right fun _ => forall_congr' fun y =>
      forall_congr' fun hy => not_congr (e y hy)
  rw [Vacant67.singleton hb,Vacant67.singleton hb,Vacant67.chance,Vacant67.chance]
  exact if_congr p rfl rfl

def level (d b : ℝ) (s : Space i t) := average d fun x => single b x s

lemma shift (hd : 0 < d) (hb : 0 < b) (hl : 0 ≤ L)
    (ha : ∀ x, Star53.act b t x ≤ L)
    (hr : ∀ y, ((ball G y).card:ℝ) ≤ R) {E : Finset V}
    (he : (E.card:ℝ) ≤ W) (hp : 0 ≤ R)
    (h : Local56.ext E s = Local56.ext E r) :
    |level d b s - level d b r| ≤ d/(Fintype.card V:ℝ)*(W*R*L) := by
  have v (x : V) (j : Space i t) : 0 ≤ single b x j ∧ single b x j ≤ L :=
    bounded hb (ha x) (mem_singleton_self x) j
  unfold level average
  rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ d/(Fintype.card V:ℝ)),
    ← sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← sum_subset (subset_univ (halo G E))
    (fun x _ hx => sub_eq_zero.mpr (unaffected hb h hx))]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have w := (halo_card hr E).trans (mul_le_mul_of_nonneg_right he hp)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right w hl)
  rw [← nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun x _ => abs_sub_le_iff.mpr
    ⟨(sub_le_self _ (v x r).1).trans (v x s).2,(sub_le_self _ (v x s).1).trans (v x r).2⟩
#print axioms shift

end Mean69
