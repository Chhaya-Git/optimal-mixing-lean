module
public import Direction59

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Trim59
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}


open Local56 Independent44 Lift52
open Star53 (act)
variable {C : Type*} {G N : Network V} {S : V → Finset C}
    {i : C} {t : LState G S} {x y : V} {b z : ℝ} {s r : Space i t}
    {F : Space i t → V → ℝ}

open Rows55
variable {D : Finset V} {U : Finset V}

open Next57
variable {H : ℝ} {w : Space i t → ℝ}

variable {v : V} {W : V → V → ℝ} {R h : ℝ}

variable {D' : V → Finset V}

lemma drop (hb : 0 < b) (hs : Supported F) (g : Directed G N D' h)
    (hh : 0 < h) (hz : 0 < z) (hu : ∀ y, h * Star53.act b t y ≤ z^2)
    (s : Space i t) :
    let a := Star53.act b t
    (data F b).J a N s - (data F b).J a G s ≤
      z * ((∑ x, ∑ y ∈ D' x, pay b F s x y) / h + energy a (F s)) := by
  intro a
  let f := Star53.prod a (fun x _ => F s x)
  have hf : ∀ x y, f x y = f y x := by
    intro x y
    unfold f Star53.prod;ring
  change edges N f - edges G f ≤ _
  rw [remove g f hf]
  have p : ∀ x, ∀ y ∈ D' x, - f x y ≤
      z/2 * (pay b F s x y/h + fee b F s x y) := by
    intro x y hy
    have e := Trim59.split hb hs (g.sub x hy) hh hz (hu y) s
    exact le_trans (le_of_eq (by unfold f Star53.prod a;ring)) e
  have k := sum_le_sum (s:=univ) fun x _ => sum_le_sum (p x)
  simp only [sum_add_distrib,←mul_sum,←sum_div] at k
  dsimp only [a]
  linarith only [k,mul_le_mul_of_nonneg_left (receive hb F s g.sub) hz.le]

def bill (F : Space i t → V → ℝ) (b : ℝ) (W : V → V → ℝ) (x : V) (s : Space i t) :=
  Star53.act b t x * (3 * (F s x)^2 + 2 * work F b W s x)

lemma cover_row (hb : 0 < b) (hs : Supported F) (g : Directed G N D' h)
    (hw : weightOK G W) (x : V) (hc : ∀ y ∈ D' x,
      ∑ v ∈ G.nb y ∩ ball G x, Star53.act b t v ≤ 1) :
    let μ := mass b i t
    mean μ (fun s => ∑ y ∈ D' x, pay b F s x y) ≤ h * mean μ (bill F b W x) := by
  intro μ
  have hn : 0 ≤ mean μ (bill F b W x) := by
    refine sum_nonneg fun s _ => mul_nonneg (pos hb s).le (mul_nonneg (rate_pos hb x t).le
      (add_nonneg (by positivity) (mul_nonneg (by norm_num) ?_)))
    exact sum_nonneg fun v _ => mul_nonneg (hw.1 x v) (gnn hb _ _ _ _)
  rw [←many]
  refine (sum_le_card_nsmul _ _ (mean μ (bill F b W x)) (fun y hy => ?_)).trans ?_
  · unfold pay bill
    rw [scalar,scalar,Star53.add,scalar,scalar]
    exact mul_le_mul_of_nonneg_left (corner hb hs (g.sub x hy) hw (hc y hy)) (rate_pos hb x t).le
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (g.cap x) hn

end Trim59
