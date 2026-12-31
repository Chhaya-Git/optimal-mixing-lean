module
public import CostU50

@[expose] public section

/-! The two empirical tests used to force every colour to receive
a substantial incoming probability. Count only eligible centres. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Frame45 Independent44 Rare44 Redraw48
open Roots50 Column50
namespace ObserveU50
set_option maxHeartbeats 2000000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {x : V} {ℓ K R : ℝ}

def bound (V : Type*) [Fintype V] (ℓ : ℝ) := 4 * (Fintype.card V:ℝ) * ℓ / exp ℓ
def rate (V : Type*) [Fintype V] (ℓ : ℝ) := (Fintype.card V:ℝ) / ℓ^24
def scale (V : Type*) [Fintype V] (ℓ : ℝ) := (Fintype.card V:ℝ) / ℓ

def Classes (A : Network V) (ℓ : ℝ) :=
  ∀ W : Finset V, Indep A W → (W.card:ℝ) ≤ bound V ℓ

def Seen (ℓ : ℝ) (x : V) (s : LState G L) := 10^7 * scale V ℓ ≤ observed ℓ x s

def Enough (R ℓ : ℝ) (x : V) (s : LState G L) := 10^4 * scale V ℓ < bulk R ℓ x s

def Large (R ℓ : ℝ) (x : V) (s : LState G L) := ∃ i, rate V ℓ ≤ use R ℓ x s i

lemma count (h : Induced G A) (hb : Classes A ℓ) (x : V) (i : C) (s : LState G L) :
    ∑ v : Root G L x, ind (colour i v s) ≤ bound V ℓ := by
  let W := (univ : Finset (Root G L x)).filter (fun v => colour i v s)
  have hi : Indep A (W.image Subtype.val) := by
    intro y hy v hv he
    obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
    obtain ⟨v,hv',rfl⟩ := mem_image.mp he
    have h1 := h.2 y.1 y.2.2.2.1 v.1 hv v.2.2.2.1
    have h2 : s.1.val y.1 = i := (mem_filter.mp hy').2
    have h3 : s.1.val v.1 = i := (mem_filter.mp hv').2
    exact s.1.2 _ _ h1 (h2.trans h3.symm)
  have hh := hb _ hi
  rw [card_image_of_injective _ Subtype.val_injective] at hh
  exact (mass_eq_card (fun v : Root G L x => colour i v s)).trans_le hh

variable (H : Frame G L ℓ K)
include H

theorem modest (x : V) (R : ℝ) (F : LState G L → ℝ) :
    10^7 * scale V ℓ * (part F (Seen ℓ x) - part F (Enough R ℓ x)) ≤
      4 * (10^4 * scale V ℓ + (1+exp ℓ)^3) * normSq F +
        4 * exp ℓ * CostU50.cost x F := by
  have hp : 0 ≤ scale V ℓ := div_nonneg (Nat.cast_nonneg _) H.pos.le
  have he := Forecast50.test _ _ _ (ReachU50.counts H R x)
    (show 0 ≤ 10^4 * scale V ℓ + (1+exp ℓ)^3 by positivity) F (Seen ℓ x)
    (show 0 ≤ 10^7 * scale V ℓ by positivity) (fun _ h => h)
  rw [CostU50.zero,mul_zero,add_zero] at he
  refine he.trans (add_le_add le_rfl ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (CostU50.neighbours H F x R) (by norm_num)

theorem colours (h : Induced G A) (hb : Classes A ℓ) (x : V) (R : ℝ)
    (F : LState G L → ℝ) (he : 2*(1+exp ℓ)^3 ≤ rate V ℓ) :
    rate V ℓ ^ 2 * part F (Large R ℓ x) ≤
      8 * bound V ℓ * Fintype.card V * normSq F +
        rate V ℓ * (9 * exp ℓ * CostU50.cost x F) := by
  have hl := H.pos
  have hp : 0 ≤ rate V ℓ := by unfold rate; positivity
  have hc : 0 ≤ bound V ℓ := by unfold bound; positivity
  have hd : 1 ≤ exp ℓ := Real.one_le_exp_iff.mpr hl.le
  have hh := Select50.bound _ _ _ (Roots50.unit (G:=G) (L:=L) (x:=x))
    (count h hb x) (ReachU50.colours H R x) hp hc he F
  refine hh.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ hp))
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (ReachU50.card G L x) (by positivity)) (normSq_nn F)
  linarith only [CostU50.neighbours H F x R,CostU50.first F x,
    mul_le_mul_of_nonneg_right hd (CostU50.nonneg x F)]

end ObserveU50
#print axioms ObserveU50.count
#print axioms ObserveU50.modest
#print axioms ObserveU50.colours
