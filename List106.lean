module
public import ListMoves106
public import LocalBound106
public import ListCombine106
public import Interface106

@[expose] public section

/-! The same scale κℓ appears in both the short-list test and the slowed
rate. Thus the diagonal and derivative losses have absolute coefficients. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Moves49 Spectral45 Rates49 Redraw48
open Feasible49 Flags.Secant.Adaptive Graph49
namespace HighList106
set_option maxHeartbeats 2000000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {ℓ κ : ℝ} {x y : V} {i : ↥(L x)}

section
variable (H : High105.Frame G L ℓ (κ*ℓ))
    (hn : exp ℓ ^ 6 ≤ Fintype.card V)
    (hb : bilinear G (exp ℓ)) (he : expansion G (exp ℓ))
    (hban : ∀ y, ((univ \ L y).card : ℝ) + 1 ≤ ℓ^2)
    (hsub : ∀ y, G.nb y ⊆ A.nb y)
    (hc : Weights49.cap (Fintype.card C) ℓ ≤ 1)
include H hn hb he hban hsub hc

theorem fixed (f : LState G L → ℝ) (x : V) (i : ↥(L x)) :
    let F := field (x:=x) (i:=i) (κ*ℓ) f
    let M := mark G L x i
    part F (fun s => Frame45.short M (κ*ℓ) s x) ≤
      part F (fun s => ¬High105.coarse105 (κ*ℓ) ℓ s) + (1/32 + Weights49.noise ℓ) * normSq F +
      300 * (∑ y ∈ univ.erase x, weight A G (Fintype.card C) ℓ x y *
        Derivative49.site (κ*ℓ) F y) + HighListDistant106.far (HighMoves106.frame H hban x i) x F := by
  intro F M
  let J := HighMoves106.frame H hban x i
  have h := HighListNear106.weighted J x hn hb he F 32
  rw [HighListDistant106.parts] at h
  have hc' := HighListCombine106.combine J x F
  have hl := HighListFeasible106.local_bound H hc hsub F
  have heq : (fun s : Env G L x i => ¬High105.coarse105 (κ*ℓ) ℓ s) =
      High105.exceptional G (mark G L x i) ℓ (κ*ℓ) := by
    funext s
    exact propext not_le
  rw [heq]
  unfold M
  unfold HighListDistant106.near at h
  linarith only [h,hc',hl]

theorem weighted (hκ : 1 ≤ κ) (f : LState G L → ℝ) :
    shortMass (κ*ℓ) (κ*ℓ) f ≤
      ChargeG50.lost (κ*ℓ) f (fun _ _ => High105.coarse105 (κ*ℓ) ℓ) +
      loss κ ℓ * energy (κ*ℓ) f + 300 * Derivative49.form (κ*ℓ) f (weight A G (Fintype.card C) ℓ) := by
  have h := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun i _ =>
    fixed H hn hb he hban hsub hc f x i
  simp only [sum_add_distrib, ← mul_sum, total] at h
  have hf := HighListDistant106.aggregate H hn hb he hκ f hban
  unfold shortMass ChargeG50.lost loss Derivative49.form
  linarith only [h,hf]

end

/-- A single choice of weights works simultaneously for all pin sets. -/
theorem list : HighMoment106.ListEstimate V C := by
  intro G A L ℓ κ m H htop hn hb he hban hsub hκ hk hd hm
  obtain ⟨hc,hl,hm'⟩ := HighListScale106.bound H htop hκ hk
  refine ⟨HighListFeasible106.feasible_weight H hc hd (hm'.trans hm),fun f => ?_⟩
  have ht := HighListScale106.long (mul_pos (zero_lt_one.trans_le hκ) H.pos) f
  have hw := weighted H hn hb he hban hsub hc hκ f
  linarith only [ht,hw,mul_le_mul_of_nonneg_right hl (energy_nn (κ*ℓ) f)]

end HighList106
#print axioms HighList106.fixed
#print axioms HighList106.weighted
#print axioms HighList106.list
