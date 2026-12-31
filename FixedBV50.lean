module
public import ScoreBV50
public import BudgetBV50

@[expose] public section

/-! A fixed sparse vector satisfies the clipped row estimate with exponentially small failure probability. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TiltBO50 DrawO50 SlotsBF50 EnsembleY50 RangeF50
namespace FixedBV50
set_option maxHeartbeats 1800000
variable {V I : Type*} [Fintype V] [Fintype I] {G : Network V}
    {f g : V → ℝ} {p a b : I → ℝ} {X Y S T : Finset V}
    {n d m k q : ℕ} {ℓ r D A B L z : ℝ} {x w t σ : ℝ} {i j : ℤ}

open OrbitBV50 PermutationBV50 BudgetBV50 ScoreBV50 RowBV50

def level (n : ℕ) (f : V → ℝ) := 11/10*energy f+8*n

variable {u : V → I} {o : I} (H : Range (Fintype.card V) d q ℓ) (h : Fintype.card V*d=2*m)
    (hi : Fintype.card I ≤ 9*d) (ha : ∀ i, |a i| ≤ cap d ℓ)
    (hx : (Fintype.card V:ℝ) ≤ 2*X.card) (hu : energy (a ∘ u) ≤ 1024*Fintype.card V)
include H h hi ha hx hu

lemma permuted (e : Deals V d m) :
    ((fails a (ℓ^6) (level (Fintype.card V) (a ∘ u)) (labels X u e)).card:ℝ) /
       Fintype.card (Equiv.Perm (Exterior X d)) ≤ exp (-(7*bound (Fintype.card V) ℓ)) := by
  let w := labels X u e
  have hd := Nat.cast_pos.mp H.data.hd
  have hp : 0 < Fintype.card X := by
    rw [Fintype.card_coe]
    exact Nat.cast_pos.mp (show 0 < (X.card:ℝ) by linarith [H.data.hn])
  have hm : Fintype.card X * second (PermutationBV50.dist w) a ≤ energy (a ∘ u) := by
    rw [PermutationBV50.moments,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,
      ← mul_div_assoc,mul_div_mul_left _ _ (by positivity)]
    exact (div_le_iff₀' H.data.hd).mpr (OrbitBV50.moments X u a e)
  have ht := BudgetBV50.variance H (s:=Fintype.card X) (by rwa [Fintype.card_coe]) (hm.trans hu)
  have he := PermutationBV50.probability hd hp (a:=a)
    (fun i => tolerance H (ha i)) (by unfold tilt; positivity)
    (BudgetBV50.limit H) w ht (level (Fintype.card V) (a ∘ u))
  refine (le_trans ?_ he).trans (exp_le_exp.mpr ?_)
  · apply le_of_eq
    congr 3
    exact Subsingleton.elim _ _
  rw [Fintype.card_prod,Fintype.card_fin,level]
  have hh := histogram H h hi (show Fintype.card X ≤ Fintype.card V by
    rw [Fintype.card_coe];exact card_le_univ _)
  have hw : tilt ℓ^2*Fintype.card V = bound (Fintype.card V) ℓ := by
    rw [tilt,bound,div_pow,one_pow,← pow_mul,one_div,inv_mul_eq_div]
  linarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg (tilt ℓ)),hh,hw,BudgetBV50.floor H,
    show 0 ≤ PayBP50.floor (Fintype.card V) d by unfold PayBP50.floor;positivity]

theorem regular (ho : ∀ x ∈ X, u x=o) :
    uniform d (fun G : Network V =>
      level (Fintype.card V) (a ∘ u) < score G X d (ℓ^6) (a ∘ u)) ≤
      exp (-(6*bound (Fintype.card V) ℓ)) := by
  have hd := Nat.cast_pos.mp H.data.hd
  have hs := TinyM50.order H.data
  apply le_of_mul_le_mul_left _ (exp_pos (-4*(d:ℝ)^2))
  refine (SimpleBM50.conditioning hd h (by omega) _).trans ?_
  refine (TargetBN50.mono ?_).trans ((AverageBV50.transfer ho h
    (permuted H h hi ha hx hu)).trans ?_)
  · rintro e ⟨hs,he⟩
    rw [exceeds,ScoreBV50.identity hd hs]
    exact he
  rw [← exp_add]
  exact exp_le_exp.mpr (by linarith only [PayBP50.low H,BudgetBV50.floor H,sq_nonneg (d:ℝ)])

end FixedBV50
#print axioms FixedBV50.regular
