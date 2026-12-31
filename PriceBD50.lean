module
public import UnionBD50

@[expose] public section

/-! There are at most two choices per vertex for the overlap inside S. -/
noncomputable section
open scoped Classical
open Finset Real PaperB EnsembleY50 ScopeH50 GraphY50 EdgesT50
namespace PriceBD50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {G : Network V} {A B S T X : Finset V}
  {d n j s t : ℕ} {ℓ p a b u : ℝ}

open UnionBD50

def bracket (d j : ℕ) (a : ℝ) := 2*exp 1/a*(4*exp 1*d*a/j)^j

variable (hd : 0 < d) (hj : 0 < j) (hn : 8*(d+1) ≤ Fintype.card V)
    (hm : 4*(j*s) ≤ Fintype.card V*d)
include hd hj hn hm

lemma single (S T : Finset V) (hS : S.card = s)
    (hp : 0 < a) (ht : T.card ≤ (Fintype.card V:ℝ)*a) :
    uniform d (HitI50.many (candidates S T) (j*s)) ≤
      (4*exp 1*d*a/j)^(j*s) := by
  have hv : 0 < (Fintype.card V:ℝ) := by exact_mod_cast (show 0 < Fintype.card V by omega)
  let r := (Fintype.card V:ℝ)*a/j
  have hr : 0 < r := by unfold r; positivity
  have he : (candidates S T).card ≤ (↑(j*s:ℕ):ℝ)*r := by
    refine (Nat.cast_le.mpr (size S T)).trans ?_
    rw [hS,Nat.cast_mul,Nat.cast_mul]
    refine (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)).trans_eq ?_
    unfold r
    field_simp
  refine (HitI50.tail _ hd hn hm).trans ?_
  refine (mul_le_mul_of_nonneg_right (BinomialI50.choose _ hr he) (by positivity :
    0 ≤ (4*(d:ℝ)/Fintype.card V)^(j*s))).trans_eq ?_
  rw [← mul_pow]
  congr 1
  unfold r
  field_simp

lemma inside (S : Finset V) (hS : S.card = s) (hu : 0 < u) (hs : 0 < s) :
    uniform d (fun G => ∃ T : Finset V, T ⊆ S ∧ T.card ≤ (Fintype.card V:ℝ)*u ∧
      HitI50.many (candidates S T) (j*s) G) ≤
      2^s*(4*exp 1*d*min ((s:ℝ)/Fintype.card V) u/j)^(j*s) := by
  have hv : 0 < (Fintype.card V:ℝ) := by exact_mod_cast (show 0 < Fintype.card V by omega)
  let E := S.powerset.filter (fun T => T.card ≤ (Fintype.card V:ℝ)*u)
  refine (UnionH50.union d E (fun T => HitI50.many (candidates S T) (j*s)) ?_).trans ?_
  · rintro G ⟨T,hT,ht,he⟩
    exact ⟨T,mem_filter.mpr ⟨mem_powerset.mpr hT,ht⟩,he⟩
  have he (T : Finset V) (hT : T ∈ E) :
      T.card ≤ (Fintype.card V:ℝ)*min ((s:ℝ)/Fintype.card V) u := by
    rw [mul_min_of_nonneg _ _ hv.le,mul_div_cancel₀ _ hv.ne']
    exact le_min (Nat.cast_le.mpr ((card_le_card
      (mem_powerset.mp (mem_filter.mp hT).1)).trans_eq hS)) (mem_filter.mp hT).2
  refine (sum_le_sum fun T hT => single hd hj hn hm S T hS
    (lt_min (by positivity) hu) (he T hT)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h := (card_filter_le S.powerset
    (fun T => T.card ≤ (Fintype.card V:ℝ)*u)).trans_eq (card_powerset S)
  rw [hS] at h
  exact_mod_cast h

theorem outer (hu : 0 < u) (hs : 0 < s) :
    uniform d (event (V:=V) u s j) ≤
      bracket d j (min ((s:ℝ)/Fintype.card V) u)^s := by
  have hv : 0 < (Fintype.card V:ℝ) := by exact_mod_cast (show 0 < Fintype.card V by omega)
  let E := (univ : Finset V).powersetCard s
  let Q := fun S (G : Network V) => ∃ T : Finset V, T ⊆ S ∧ T.card ≤ (Fintype.card V:ℝ)*u ∧
      HitI50.many (candidates S T) (j*s) G
  have he : ∀ G : Network V, event u s j G → ∃ S ∈ E, Q S G := by
    rintro G ⟨S,T,hS,hT⟩
    exact ⟨S,mem_powersetCard.mpr ⟨subset_univ _,hS⟩,T,hT⟩
  refine (UnionH50.union d E Q he).trans ?_
  refine (sum_le_sum fun S hS => inside hd hj hn hm S (mem_powersetCard.mp hS).2 hu hs).trans ?_
  let a := min ((s:ℝ)/Fintype.card V) u
  have hp : 0 < a := lt_min (by positivity) hu
  have he : (univ : Finset V).card ≤ (s:ℝ)*(1/a) := by
    rw [card_univ,← mul_div_assoc,mul_one,le_div_iff₀ hp,mul_comm]
    exact (le_div_iff₀ hv).mp (min_le_left _ _)
  rw [sum_const,nsmul_eq_mul,card_powersetCard]
  refine (mul_le_mul_of_nonneg_right (BinomialI50.choose _ (by positivity) he) (by positivity :
    0 ≤ (2:ℝ)^s*(4*exp 1*d*a/j)^(j*s))).trans_eq ?_
  rw [pow_mul,← mul_pow,← mul_pow]
  change _ = bracket d j a ^ s
  unfold bracket
  congr 1
  ring

end PriceBD50
#print axioms PriceBD50.outer
