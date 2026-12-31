module
public import Delete70
public import Penalty70

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Moment70
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open Rare44 ScopeH50 CutsC50 GraphY50 EdgesT50
open CompareZ50 MultiplicityP50
variable {G : Network V} {A B S T : Finset V} {D : Links V}
  {d n m k p j : ℕ} {ℓ a b u t v ε : ℝ}


open EnsembleY50

theorem expect [Nonempty V] (hd : 0 < d) (htk : 0 < k) (hk : T.card = k)
    (hl : 0 ≤ L) (hm : 2*L ≤ 1)
    (he : 1/(d:ℝ) + (2*((k:ℝ)+p)+3*d+4)/Fintype.card V ≤ ε) (hε : ε ≤ 1) :
    ∑ G ∈ ensemble V d, poly (response G L T) p ≤
    (Nat.choose (Fintype.card V) p:ℝ)*(exp (-priceCut (Fintype.card V) d L ε k p)
      * (ensemble V d).card) := by
  unfold poly
  rw [sum_comm,←card_univ (α:=V),←card_powersetCard,←nsmul_eq_mul,←sum_const]
  rw [card_univ]
  exact sum_le_sum fun S hs =>
    contract hd htk hk (mem_powersetCard.mp hs).2 hl hm he hε

def high (T : Finset V) (p : ℕ) (a L : ℝ) (G : Network V) :=
  (Nat.choose (Fintype.card V) p:ℝ)*a^p ≤ poly (response G L T) p

theorem tail [Nonempty V] (hd : 0 < d) (htk : 0 < k) (hk : T.card = k)
    (hl : 0 ≤ L) (hm : 2*L ≤ 1)
    (he : 1/(d:ℝ) + (2*((k:ℝ)+p)+3*d+4)/Fintype.card V ≤ ε) (hε : ε ≤ 1)
    (ha : 0 < a) (hp : p ≤ Fintype.card V) :
    uniform d (high T p a L) ≤ exp (-priceCut (Fintype.card V) d L ε k p) / a^p := by
  let D := ensemble V d
  let F := D.filter (high T p a L)
  let B := exp (-priceCut (Fintype.card V) d L ε k p)
  let C : ℝ := Nat.choose (Fintype.card V) p
  have hc : 0 < C := Nat.cast_pos.mpr (Nat.choose_pos hp)
  have s : (F.card:ℝ)*(C*a^p) ≤ C*(B*D.card) := by
    rw [←nsmul_eq_mul,←sum_const]
    refine le_trans ?_ (expect hd htk hk hl hm he hε)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show F ⊆ D from filter_subset _ _)
      (fun G _ _ => sum_nonneg fun S _ => prod_nonneg fun x _ => (exp_pos _).le))
    exact sum_le_sum fun G hg => (mem_filter.mp hg).2
  change (F.card:ℝ)/D.card ≤ B/a^p
  by_cases hD : D.card = 0
  · rw [hD,Nat.cast_zero,div_zero]; unfold B; positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact le_of_mul_le_mul_left (by linarith only [s]) hc
#print axioms tail

end Moment70
