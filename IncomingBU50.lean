module
public import CostBU50

@[expose] public section

/-! Sum the charge to smaller endpoints by dyadic level. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TiltBO50 ScalarBO50 BandsBR50 ActivateBR50 ScopeH50
namespace IncomingBU50
set_option maxHeartbeats 1800000
variable {V : Type*} [Fintype V] {G : Network V}
    {a b p f g y u : V → ℝ} {X Y S T : Finset V}
    {n d m k q : ℕ} {ℓ r D A B L z : ℝ} {x w : V} {σ : ℝ} {i j : ℤ}

open TallBU50 HeightBU50

def incoming (G : Network V) (k : ℕ) (u : V → ℝ) (x : V) :=
  ((G.nb x ∩ pool u k (BandsBR50.row u x)).card:ℝ) * u x^2

variable (H : Data (Fintype.card V) d ℓ) (h : Height d k ℓ) (W : Tall u ℓ)
    (hc : ImbalanceBT50.cuts d ℓ G)
include H h W hc

lemma level (i : ℤ) :
    (∑ x with BandsBR50.row u x = i, incoming G k u x) ≤
      3*(∑ x with BandsBR50.row u x=i, u x^2) +
        1/4000*(scale i^2*((k:ℝ)^2 * (pool u k i).card)) := by
  let T := univ.filter (fun x => BandsBR50.row u x=i)
  let S := pool u k i
  let M := T.filter (fun x => 3 < (G.nb x ∩ S).card)
  have hy (x : V) (hx : x ∈ T) : |u x| ≤ 2*scale i := by
    rw [← (mem_filter.mp hx).2]
    exact high _
  have hp := pos i
  have hd : Disjoint M S := by
    refine disjoint_left.mpr ?_
    intro x hx hs
    have ht := (mem_filter.mp hs).2
    have hu : 3 ≤ (k:ℝ) := by exact_mod_cast h.large
    exact (not_lt_of_ge (hy x (mem_filter.mp hx).1))
      ((show 2*scale i ≤ k*scale i by linarith only [mul_le_mul_of_nonneg_right hu hp.le,hp]).trans_lt ht)
  by_cases hi : ℓ^6 ≤ 2*scale i
  case neg =>
    have he (x : V) (hx : x ∈ T) : u x=0 := by
      by_contra! hu
      exact hi ((W.lower _ hu).trans (hy _ hx))
    refine le_trans (b:=(0:ℝ)) (sum_nonpos fun x hx => ?_) (by positivity)
    simp [incoming,he _ hx]
  have hh := CostBU50.fit H h W hi
  have hm := hc M S hd hh.2
  have he : Rows63.count G M S - 3*M.card ≤
      6*((k:ℝ)^2*S.card/100000) := by
    change Rows63.count G M S ≤ 3*M.card + 6*CostBU50.cost ℓ (Fintype.card V) d S.card at hm
    linarith only [hm,show CostBU50.cost ℓ (Fintype.card V) d S.card ≤
      (k:ℝ)^2*S.card/100000 from hh.1]
  have hw : ∑ x ∈ T, (incoming G k u x - 3*u x^2) ≤
      (Rows63.count G M S - 3*M.card) * (4*scale i^2) := by
    conv => rhs;rw [Rows63.count,show (3:ℝ)*M.card = ∑ _ ∈ M, (3:ℝ) by simp [mul_comm],← sum_sub_distrib,sum_mul,show M=T.filter (fun x => 3 < (G.nb x ∩ S).card) by rfl,sum_filter]
    refine sum_le_sum fun x hx => ?_
    rw [incoming,(mem_filter.mp hx).2,← sub_mul]
    change (((G.nb x ∩ S).card:ℝ)-3)*u x^2 ≤ _
    split
    · rename_i ha
      refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (by exact_mod_cast ha.le))
      linarith only [pow_le_pow_left₀ (abs_nonneg _) (hy _ hx) 2,sq_abs (u x)]
    rename_i ha
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast not_lt.mp ha))
      (sq_nonneg _)
  rw [sum_sub_distrib,← mul_sum] at hw
  change (∑ x ∈ T, incoming G k u x) ≤ 3*(∑ x ∈ T,u x^2) +
    1/4000*(scale i^2*((k:ℝ)^2*S.card))
  linarith only [hw,mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 4*scale i^2),
    show 0 ≤ scale i^2*(k:ℝ)^2*S.card by positivity]

theorem bound : (∑ x, incoming G k u x) ≤ 3001/1000*energy u := by
  have he := sum_le_sum (s:=levels u) (fun i _ => level H h W hc i)
  have hw (x : V) (hx : x ∈ univ) : BandsBR50.row u x ∈ levels u := mem_image_of_mem _ hx
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_fiberwise_of_maps_to hw,
    sum_fiberwise_of_maps_to hw] at he
  exact he.trans (by
    change 3*energy u+_ ≤ _
    linarith only [pool_total u (show 0 < k by have := h.large;omega),PolarBS50.nonnegative u])

end IncomingBU50
#print axioms IncomingBU50.bound
