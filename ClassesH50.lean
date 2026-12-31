module
public import ScopeH50

@[expose] public section

/-! The uniform independent-set size bound. A violating set
contains a witness just above the threshold. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 EnsembleY50 AvoidZ50
namespace ClassesH50
set_option maxHeartbeats 1700000
variable {V I : Type*} [Fintype V] {G : Network V} {A B : Finset V}
  {d n q m : ℕ} {ℓ p r u t x y W T R K : ℝ}

open ScopeH50
variable (D : Data n d ℓ)
include D

lemma threshold : 2 ≤ scale n d ℓ := by
  rw [scale,le_div_iff₀ D.hd]
  linarith only [mul_le_mul_of_nonneg_left D.hl D.hn.le,D.order,D.hn]

lemma rate (h : 4*scale n d ℓ ≤ (m:ℝ)) (h' : (m:ℝ) ≤ 4*scale n d ℓ+1) :
    3*ℓ ≤ ExchangeZ50.rate n d m * ((m:ℝ)-1) := by
  have hm : (m:ℝ) ≤ ℓ * size n d ℓ := by
    linarith only [h',mul_le_mul_of_nonneg_right D.hl (show 0 ≤ size n d ℓ by
      linarith [D.size_one]),D.small,D.size_one]
  have ht : 7/2*scale n d ℓ ≤ (m:ℝ)-1 := by linarith [threshold D]
  have hp : 0 ≤ 1-1/ℓ := sub_nonneg.mpr
    ((div_le_one D.hℓ).mpr (by linarith [D.hl]))
  have hr := mul_le_mul (D.lower hm) ht
    (by linarith [threshold D]) (by unfold ExchangeZ50.rate; positivity)
  refine le_trans ?_ hr
  have hn := D.hn
  have hd := D.hd
  have hl := D.hℓ
  unfold scale
  field_simp
  linarith [D.hl]

omit D in
theorem single (H : Data (Fintype.card V) d ℓ)
    (h : 4*scale (Fintype.card V) d ℓ ≤ (A.card:ℝ))
    (h' : (A.card:ℝ) ≤ 4*scale (Fintype.card V) d ℓ+1) :
    uniform d (fun G => Indep G A) ≤
      exp (-(2*size (Fintype.card V) d ℓ) - ℓ*A.card) := by
  refine (InternalZ50.indep A (Nat.cast_pos.mp H.hn) (Nat.cast_pos.mp H.hd)).trans
    (exp_le_exp.mpr ?_)
  have he : 1 ≤ A.card := by
    exact_mod_cast (show 1 ≤ (A.card:ℝ) by linarith [H.scale_one])
  have hu : 2*((EdgesT50.keys A).card:ℝ) = A.card*((A.card:ℝ)-1) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub he,Nat.cast_one] using
      congrArg Nat.cast (α:=ℕ) (β:=ℝ) (InternalZ50.size A)
  have ht := mul_le_mul_of_nonneg_right (rate H h h') (Nat.cast_nonneg (α:=ℝ) A.card)
  unfold size
  linarith only [ht,mul_le_mul_of_nonneg_right h H.hℓ.le,congrArg
    (fun t => t*ExchangeZ50.rate (Fintype.card V) d A.card) hu]

omit D in
theorem classes (H : Data (Fintype.card V) d ℓ) :
    uniform d (fun G : Network V => ¬ObserveU50.Classes G ℓ) ≤
      exp (-size (Fintype.card V) d ℓ) := by
  let a := 4*scale (Fintype.card V) d ℓ
  have he : ObserveU50.bound V ℓ = a := by unfold ObserveU50.bound a scale; rw [H.log]; ring
  refine le_trans (WitnessH50.single
    (P:=fun A => a ≤ A.card ∧ (A.card:ℝ) ≤ a+1)
    (f:=fun A G => Indep G A) ?_ (fun A h => single H h.1 h.2)) ?_
  · intro G hG
    unfold ObserveU50.Classes at hG
    push Not at hG
    obtain ⟨A,hA,ht⟩ := hG
    rw [he] at ht
    obtain ⟨B,hs,hb,hb'⟩ := UnionH50.extract A ht.le (by unfold a; linarith [H.scale_one])
    exact ⟨B,⟨hb,hb'⟩,fun x hx y hy hy' => hA x (hs hx) y hy (hs hy')⟩
  exact exp_le_exp.mpr (by linarith [H.price])

end ClassesH50
#print axioms ClassesH50.single
#print axioms ClassesH50.classes
