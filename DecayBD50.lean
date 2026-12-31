module
public import PriceBD50

@[expose] public section

/-! The failure bound is summable uniformly in the test size. -/
noncomputable section
open scoped Classical
open Finset Real PaperB EnsembleY50 ScopeH50 GraphY50 EdgesT50
namespace DecayBD50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {G : Network V} {A B S T X : Finset V}
  {d n j s t : ℕ} {ℓ p a b u : ℝ}

open PriceBD50 UnionBD50

lemma homogeneous (hj : 1 ≤ j) (ha : 0 < a) (hb : 0 < b) :
    bracket d j a = (a/b)^(j-1)*bracket d j b := by
  have h : 4*exp 1*d*a/j = (a/b)*(4*exp 1*d*b/j) := by field_simp
  have ht : (a/b)^j = (a/b)^(j-1)*(a/b) := by
    rw [← pow_succ,Nat.sub_add_cancel hj]
  rw [bracket,bracket,h,mul_pow,ht]
  field_simp

lemma decay (hj : 2 ≤ j) (hu : 0 < u) (ha : 0 < a) (hs : 0 < s)
    (h : a ≤ u) (hb : bracket d j u ≤ 1/2) :
    bracket d j a ^ s ≤ a/u * (1/2)^s := by
  rw [homogeneous (by omega : 1 ≤ j) ha hu,mul_pow]
  have hn : 0 ≤ a/u := by positivity
  have hp : a/u ≤ 1 := (div_le_one hu).mpr h
  have he := pow_le_of_le_one hn hp (by omega : j-1 ≠ 0)
  refine mul_le_mul ?_ (pow_le_pow_left₀ (by unfold bracket; positivity) hb _) ?_ hn
  · exact (pow_le_of_le_one (by positivity) (he.trans hp) (by omega : s ≠ 0)).trans he
  unfold bracket
  positivity


theorem probability (hd : 0 < d) (hn : 8*(d+1) ≤ Fintype.card V) (hu : 0 < u)
    (hs : 4*u ≤ 1) (hj : 2 ≤ j) (hb : bracket d j u ≤ 1/2) :
    uniform d (fun G : Network V =>
      ¬Stable65.few G ((Fintype.card V:ℝ)*u) (4*j)) ≤ 2/((Fintype.card V:ℝ)*u) := by
  let E := sizes (Fintype.card V) d j
  have hp : 0 < (Fintype.card V:ℝ) := by exact_mod_cast (show 0 < Fintype.card V by omega)
  have fixed : ∀ s ∈ E, uniform d (event (V:=V) u s j) ≤
      (s:ℝ)*(1/((Fintype.card V:ℝ)*u))*(1/2)^s := by
    intro s hs
    obtain ⟨-,hh,hm⟩ := mem_filter.mp hs
    refine (outer hd (by omega : 0 < j) hn hm hu hh).trans ?_
    refine (decay hj hu (lt_min (by positivity) hu) hh (min_le_right _ _) hb).trans ?_
    refine (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (min_le_left ((s:ℝ)/Fintype.card V) u) hu.le)
      (by positivity : 0 ≤ (1/2:ℝ)^s)).trans_eq ?_
    ring
  refine (LawM50.mono d (A₀:=fun G => ∃ s ∈ E, event u s j G)
    (fun _ hr => failure hr hs)).trans ?_
  refine (UnionH50.union d E (fun s => event u s j) (fun _ h => h)).trans ?_
  exact (sum_le_sum fixed).trans ((GeometricM50.sum E _ (by positivity)).trans_eq (by ring))

end DecayBD50
#print axioms DecayBD50.probability
