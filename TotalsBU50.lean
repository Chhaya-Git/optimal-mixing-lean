module
public import ChargeBU50

@[expose] public section

/-! Regularity controls the charge to larger endpoints. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TiltBO50 ScalarBO50 BandsBR50 ActivateBR50 ScopeH50
namespace TotalsBU50
set_option maxHeartbeats 1800000
variable {V : Type*} [Fintype V] {G : Network V}
    {a b p f g y u : V → ℝ} {X Y S T : Finset V}
    {n d m k q : ℕ} {ℓ r D A B L z : ℝ} {x w : V} {σ : ℝ} {i j : ℤ}

open TallBU50 HeightBU50 NearBR50 IncomingBU50

lemma incoming (G : Network V) (u : V → ℝ) (k d : ℕ) :
    (∑ x, ∑ w, if w ∈ G.nb x ∩ pool u k (BandsBR50.row u x)
       then 4/7*√(d:ℝ)*u x^2 else 0) =
      4/7*√(d:ℝ)*∑ x, IncomingBU50.incoming G k u x := by
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_ite_mem _ (fun _ => 4/7*√(d:ℝ)*u x^2),sum_const,nsmul_eq_mul,
    IncomingBU50.incoming]
  ring

lemma outgoing (hr : ∀ x, (G.nb x).card = d) (u : V → ℝ) (hd : 0 < d) :
    (∑ x, ∑ w, if x ∈ G.nb w then 7/4/√(d:ℝ)*u w^2 else 0) =
      7/4*√(d:ℝ)*energy u := by
  rw [sum_comm,energy,mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [Fintype.sum_ite_mem _ (fun _ => 7/4/√(d:ℝ)*u w^2),sum_const,nsmul_eq_mul,hr]
  field_simp
  rw [Real.sq_sqrt (by positivity)]

theorem bound (H : Data (Fintype.card V) d ℓ) (h : Height d k ℓ) (W : Tall u ℓ)
    (hc : ImbalanceBT50.cuts d ℓ G) (hr : ∀ x, (G.nb x).card=d) :
    let r := (d:ℝ)/Fintype.card V
    2*|(∑ x, ∑ w, charge G r (mark u) u x w) -
      (∑ x, ∑ w, near G r k (mark u) u x w)| ≤
      347/100*√(d:ℝ)*energy u := by
  intro r
  have hd := Nat.cast_pos.mp H.hd
  have hk : 0 < k := by have := h.large;omega
  have he := sum_le_sum (s:=univ) (fun x _ => sum_le_sum (s:=univ) fun w _ =>
    ChargeBU50.entry G u x w (by unfold r;positivity : 0 ≤ r) hd hk)
  simp only [sum_add_distrib,incoming,outgoing hr u hd,← mul_sum,← sum_mul] at he
  have hs : 4*(r/k)*(∑ x,mark u x) ≤ √(d:ℝ)/10000 := by
    refine le_trans ?_ (reserve H h)
    have hm : r*(∑ x,mark u x) ≤ 10000*((d:ℝ)/ℓ^4) := sparse H W
    simp only [div_eq_mul_inv]
    have hp := H.hℓ
    simp only [div_eq_mul_inv] at hm
    linarith only [mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (k:ℝ)⁻¹),
      show 0 ≤ (k:ℝ)*ℓ by positivity]
  simp only [← sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  refine he.trans ?_
  change 4/7*√(d:ℝ)*(∑ x, IncomingBU50.incoming G k u x) +
    7/4*√(d:ℝ)*energy u + 4*(r/k)*(∑ x, mark u x)*energy u ≤ _
  have hp := PolarBS50.nonnegative u
  linarith only [mul_le_mul_of_nonneg_right hs hp,
    mul_le_mul_of_nonneg_left (IncomingBU50.bound H h W hc) (sqrt_nonneg (d:ℝ)),
    mul_nonneg (sqrt_nonneg (d:ℝ)) hp]

end TotalsBU50
#print axioms TotalsBU50.bound
