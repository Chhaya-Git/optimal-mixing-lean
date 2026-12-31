module
public import Metric69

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

def excessLevel (d b u : ℝ) (s : Space i t) : Prop := u+2 < level d b s
def turn (d b u : ℝ) (s : Space i t) := min 1 (max 0 (level d b s - u))

lemma control (z z' : ℝ) :
    |min 1 (max 0 z) - min 1 (max 0 z')| ≤ |z-z'| := by
  rw [abs_le]
  have h := le_abs_self (z-z')
  have g := neg_le_abs (z-z')
  constructor <;> simp only [min_def,max_def] <;> split_ifs <;> linarith

omit [Fintype V] in
lemma zone_card (hr : ∀ y, ((ball G y).card:ℝ) ≤ R)
    (hn : ∀ x, N.nb x ⊆ G.nb x) (x : V) :
    ((zone G N x).card : ℝ) ≤ R*R := by
  have hr' : 0 ≤ R := le_trans (by positivity) (hr x)
  refine le_trans ?_ ((halo_card hr (ball G x)).trans
    (mul_le_mul_of_nonneg_right (hr x) hr'))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro y hy
  rcases mem_union.mp hy with h|h
  · exact mem_biUnion.mpr ⟨x,mem_insert_self _ _,h⟩
  obtain ⟨z,hz,he⟩ := mem_biUnion.mp h
  exact mem_biUnion.mpr ⟨z,mem_insert_of_mem (hn x hz),he⟩

theorem switch_on (hd : 0 < d) (hb : 0 < b) (hl : 0 ≤ L)
    (ha : ∀ x, Star53.act b t x ≤ L) (hp : 0 ≤ R)
    (hr : ∀ y, ((ball G y).card:ℝ) ≤ R)
    (hn : ∀ x, N.nb x ⊆ G.nb x)
    (hδ : d/(Fintype.card V:ℝ)*(R*R*L) ≤ δ)
    (h₁ : d/(Fintype.card V:ℝ)*(R*R*R*L) ≤ 1)
    (ht : ∀ w v, v ∈ A w → Tree G v)
    (hm : ∀ w v, v ∈ A w → Disjoint (ball G v) (ball G w))
    (hW : 0 < W)
    (hc : ∀ w, ∀ j : Space i t, u < level d b j → W ≤ drift b (A w) j) :
    Ramp N (excessLevel (i:=i) (t:=t) d b u) b R δ W := by
  refine ⟨A,turn d b u,hr,ht,hm,?_,?_,?_⟩
  · intro j; unfold turn
    rw [abs_of_nonneg (le_min zero_le_one (le_max_left _ _))]
    exact min_le_left _ _
  · intro w v _ j k hk
    refine (control _ _).trans ?_
    rw [sub_sub_sub_cancel_right]
    exact (shift hd hb hl ha hr (hr v) hp hk).trans hδ
  intro w j
  unfold mask
  split
  · rename_i h
    obtain ⟨k,he,hk⟩ := h
    have hq := (shift hd hb hl ha hr (zone_card hr hn w) hp he).trans h₁
    unfold excessLevel at hk
    have h : 1 ≤ level d b j - u := by linarith [(abs_le.mp hq).2]
    rw [turn,min_eq_left (le_max_of_le_right h),one_pow,mul_one,mul_one]
    exact hc w j (by linarith)
  rw [mul_zero]
  by_cases he : u < level d b j
  · exact mul_nonneg (hW.le.trans (hc w j he)) (sq_nonneg _)
  rw [turn,max_eq_left (sub_nonpos.mpr (le_of_not_gt he)),min_eq_right zero_le_one]
  simp

#print axioms switch_on

end Mean69
