module
public import GridBS50

@[expose] public section

/-! Transfer the two signed quadratic tests and sum over one grid. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TiltBO50 ScalarBO50 SlotsBF50 EnsembleY50 RangeF50
namespace TailBS50
set_option maxHeartbeats 1800000
variable {V I : Type*} [Fintype V] [Fintype I] {G : Network V}
    {a b p f g y u : V → ℝ} {X Y S T : Finset V}
    {n d m k q : ℕ} {ℓ r D A B L z : ℝ} {x w σ : ℝ} {i j : ℤ}

open GridBS50 FormBO50

def breach (d : ℕ) (σ : ℝ) (w : V → Label k) (G : Network V) :=
  energy (GridBS50.val ∘ w) ≤ 1024*Fintype.card V ∧
  4992*√(d:ℝ)*Fintype.card V < form G (d/(Fintype.card V:ℝ)) (GridBS50.val ∘ w)
    ((fun i => σ*GridBS50.val i) ∘ w)

variable (H : Range (Fintype.card V) d q ℓ) (h : Fintype.card V*d=2*m)
include H h

lemma bound (g : V → Label ⌊ℓ^24⌋₊) (hs : |σ|=1) :
    uniform d (breach d σ g) ≤
      exp (-(46/10)*Fintype.card V - mass (GridBS50.val ∘ g)/32) := by
  have hd := Nat.cast_pos.mp H.data.hd
  have hn := Nat.cast_pos.mp H.data.hn
  have hm : 0 < m := by have := Nat.mul_pos hn hd;omega
  have ht := TinyM50.order H.data
  let k := ⌊ℓ^24⌋₊
  have hk : (k:ℝ) ≤ ℓ^24 := Nat.floor_le (by positivity)
  have hi : Fintype.card (Label k) ≤ 9*d := by
    have hu : 10^6*ℓ^24 ≤ d := H.data.log ▸ MarginU50.power H.data.min (by decide : 24 ≤ 100)
    simp only [Label,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    exact_mod_cast (show (2:ℝ)*(k+1) ≤ 9*d by linarith [H.data.hl,H.data.high])
  by_cases he : energy (GridBS50.val ∘ g) ≤ 1024*Fintype.card V
  case neg =>
    have hf (G : Network V) : ¬ breach d σ g G := fun hg => he hg.1
    simp [uniform,hf,(exp_pos _).le]
  apply le_of_mul_le_mul_left _ (exp_pos (-4*(d:ℝ)^2))
  refine (SimpleBM50.conditioning hd h (by omega) _).trans ?_
  let L := ScaleBS50.level (Fintype.card V) d (GridBS50.val ∘ g) σ
  refine (TargetBN50.mono ?_).trans ((SwapBO50.transfer GridBS50.val (fun i => σ*GridBS50.val i) g h hm L
    (by unfold ScaleBS50.tilt; positivity : 0 ≤ ScaleBS50.tilt d)).trans ?_)
  · rintro e ⟨hs,hg⟩
    have hx := hg.2
    rw [score_eq _ hs] at hx
    exact lt_sub_iff_add_lt.mp hx
  refine (mul_le_mul_of_nonneg_left (ScaleBS50.evaluate GridBS50.val g H h
    (fun i => (GridBS50.limit _).trans hk) hs he) (exp_pos (budget _ m)).le).trans ?_
  rw [← exp_add,← exp_add]
  apply exp_le_exp.mpr
  have hh : 1000*PayBP50.floor (Fintype.card V) d ≤ Fintype.card V := by
    have hp := H.data.hd
    unfold PayBP50.floor
    field_simp
    linarith [H.data.high,H.data.hl,le_self_pow₀
      (show 1 ≤ (d:ℝ) by linarith [H.data.high,H.data.hl]) (by decide : 3≠0)]
  linarith only [PayBP50.price H h hi,PayBP50.low H,hh,H.data.hn,payment he]

theorem side (hs : |σ|=1) :
    uniform d (fun G : Network V => ∃ g : V → Label ⌊ℓ^24⌋₊, breach d σ g G) ≤
      exp (-(Fintype.card V:ℝ)/4) := by
  refine (UnionH50.union d univ (breach (k:=⌊ℓ^24⌋₊) d σ)
    (fun _ he => he.imp fun i hi => ⟨mem_univ i,hi⟩)).trans ?_
  refine (sum_le_sum (fun g _ => bound H h g hs)).trans ?_
  simp only [sub_eq_add_neg,← neg_div,exp_add,← mul_sum]
  refine (mul_le_mul_of_nonneg_left (GridBS50.count V ⌊ℓ^24⌋₊) (exp_pos _).le).trans ?_
  rw [← exp_add]
  exact exp_le_exp.mpr (by linarith only [H.data.hn])

end TailBS50
#print axioms TailBS50.side
