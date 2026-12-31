module
public import Accuracy103
public import Gap103

@[expose] public section

/-! Ordinary heat-bath accuracy is independent of the rate chosen
for the auxiliary comparison chain. -/
noncomputable section
open scoped Classical
open Finset Real Flags Flags.Secant Flags.Secant.Adaptive PaperB.Fibres
open Explicit72
namespace PaperB.Network
set_option maxHeartbeats 1900000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {n d : ℕ} {ℓ : ℝ}

theorem gap106_bound {u R : ℝ} [Nonempty V] [Nonempty (G.State C)] {w : V → V → ℝ} {m : ℕ}
    (H : ScopeH50.Data (Fintype.card V) d ℓ) (hs : (d:ℝ)^6 ≤ Fintype.card V)
    (hR : 0 ≤ R) (hR' : R ≤ 20*√(exp ℓ)/(10000*ℓ))
    (conn : ∀ i j : G.State C, Relation.ReflTransGen (G.move univ) i j)
    (hw : feasible G.near univ m w)
    (hlo : Fibre.lowTest G.uniform (G.siteLaw C u) univ (G.pin univ) w
      (1/10^10) (Allowance50.cutoff (Fintype.card V) (exp ℓ) ℓ))
    (hhi : Fibre.lower G.uniform (G.siteLaw C u) univ (G.pin univ) w
      R) :
    Walk.Accuracy.gap G.uniform (G.siteLaw C u) (1/(2*10^10)) := by
  have hl := H.hℓ
  have hn := H.hn
  have hc : (0:ℝ) < 1/10^10 := by norm_num
  have hm := Fibre.moment_of_lower G.uniform_pos hc
    (by unfold Allowance50.cutoff; positivity) hR
    (G.compatible u univ) hw hlo hhi
  have test := gap_of_moment G.uniform_pos G.uniform_sum (G.commute _) (by rw [G.edge_eq]; exact conn)
    hc (by unfold Allowance50.cutoff; positivity) hm
  intro f hf
  exact le_trans (mul_le_mul_of_nonneg_right ((penalty103 H hs).trans
    (div_le_div_of_nonneg_left (by norm_num) (by unfold Allowance50.cutoff; positivity)
      (add_le_add le_rfl (div_le_div_of_nonneg_right (add_le_add hR' le_rfl)
        (by unfold Allowance50.cutoff; positivity)))))
    (Chain.mass_nn _ G.uniform_pos f)) (test f hf)

theorem gap106 {u : ℝ} [Nonempty V] [Nonempty (G.State C)] {w : V → V → ℝ} {m : ℕ}
    (H : ScopeH50.Data (Fintype.card V) d ℓ) (hs : (d:ℝ)^6 ≤ Fintype.card V)
    (hu : 10000*ℓ ≤ u)
    (conn : ∀ i j : G.State C, Relation.ReflTransGen (G.move univ) i j)
    (hw : feasible G.near univ m w)
    (hlo : Fibre.lowTest G.uniform (G.siteLaw C u) univ (G.pin univ) w
      (1/10^10) (Allowance50.cutoff (Fintype.card V) (exp ℓ) ℓ))
    (hhi : Fibre.lower G.uniform (G.siteLaw C u) univ (G.pin univ) w
      (20*√(exp ℓ)/u)) :
    Walk.Accuracy.gap G.uniform (G.siteLaw C u) (1/(2*10^10)) := by
  have hl := H.hℓ
  have hu' : 0 < u := lt_of_lt_of_le (by positivity) hu
  exact gap106_bound H hs (by positivity)
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hu) conn hw hlo hhi

theorem gap106_base {u : ℝ} [Nonempty V] [Nonempty (G.State C)] {w : V → V → ℝ} {m : ℕ}
    (H : ScopeH50.Data (Fintype.card V) d ℓ) (hs : (d:ℝ)^6 ≤ Fintype.card V)
    (conn : ∀ i j : G.State C, Relation.ReflTransGen (G.move univ) i j)
    (hw : feasible G.near univ m w)
    (hlo : Fibre.lowTest G.uniform (G.siteLaw C u) univ (G.pin univ) w
      (1/10^10) (Allowance50.cutoff (Fintype.card V) (exp ℓ) ℓ))
    (hhi : Fibre.lower G.uniform (G.siteLaw C u) univ (G.pin univ) w
      (20*√(exp ℓ)/(10000*ℓ))) :
    Walk.Accuracy.gap G.uniform (G.siteLaw C u) (1/(2*10^10)) := by
  have hl := H.hℓ
  exact gap106_bound H hs (by positivity) le_rfl conn hw hlo hhi

end PaperB.Network
end

noncomputable section
open scoped Classical
open Finset Real Flags Flags.Secant Flags.Secant.Adaptive PaperB.Fibres
open PresetF50 RegimeF50 GeometryG50 SizeG50
namespace PaperB.Network
set_option maxHeartbeats 2400000
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]
variable {ℓ K : ℝ} {m J d : ℕ}
variable {n q t : ℕ} {η : ℝ}

lemma warm_log106 (H : ScopeH50.Data n d ℓ) (hsize : (d:ℝ)^6 ≤ n)
    (hq₀ : 2 ≤ q) (hqd : q ≤ 2*d) :
    log (n*log q/log (1+1/2)) ≤ 2*log n := by
  have hq : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hq' : (q:ℝ) ≤ 2*d := by exact_mod_cast hqd
  have hd : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have hgraph := (pow_le_pow_right₀ hd (by decide : 2 ≤ 6)).trans hsize
  have hn := H.hn
  have hl := log_pos (show 1 < (q:ℝ) by exact_mod_cast (show 1 < q by omega))
  have hc : 1/3 ≤ log (1+1/2) := by
    have hh := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (1+1/2)⁻¹)
    rw [log_inv] at hh
    norm_num at hh
    linarith only [hh]
  have hc' : 0 < log (1+1/2) := by linarith only [hc]
  have h₁ : 3*log q ≤ (n:ℝ) := by
    linarith only [log_le_sub_one_of_pos hq,hq',hgraph,
      mul_le_mul_of_nonneg_right (show 6 ≤ (d:ℝ) by linarith [H.high,H.min]) H.hd.le]
  have h₂ : n*log q/log (1+1/2) ≤ (n:ℝ)^2 := by
    rw [div_le_iff₀ hc',sq,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [h₁,mul_le_mul_of_nonneg_left hc hn.le]) hn.le
  simpa only [log_pow,Nat.cast_ofNat] using log_le_log (by positivity) h₂

theorem time106 (H : ScopeH50.Data n d ℓ) (hsize : (d:ℝ)^6 ≤ n)
    (hq₀ : 2 ≤ q) (hqd : q ≤ 2*d) (he : 0 < η) (he' : η ≤ 1)
    (ht : 10^14*(d:ℝ)^3*ℓ^11*n*log n + 2*10^10*n*log (1/η) ≤ (t:ℝ)) :
    ∃ k j : ℕ, 10^12*(d:ℝ)^3*ℓ^11*n*log (n*log q/log (1+1/2)) ≤ (k:ℝ) ∧
      2*10^10*n*log (1/η) ≤ (j:ℝ) ∧ 4*k+j ≤ t := by
  have hℓ : 1 ≤ ℓ := by linarith only [H.min]
  have hd := hℓ.trans H.high
  have hn := hd.trans H.order
  have hl : 1 ≤ log n := (le_log_iff_exp_le H.hn).mpr (by
    linarith only [H.min,H.high,H.order,exp_one_lt_d9])
  have h₀ : 1 ≤ (d:ℝ)^3*ℓ^11*n*log n := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ hd) (one_le_pow₀ hℓ)) hn) hl
  have h₁ : 0 ≤ 2*10^12*(d:ℝ)^3*ℓ^11*n*log n := by linarith only [h₀]
  have h₂ : 0 ≤ 2*10^10*(n:ℝ)*log (1/η) :=
    mul_nonneg (by positivity) (log_nonneg ((one_le_div he).mpr he'))
  refine ⟨⌈2*10^12*(d:ℝ)^3*ℓ^11*n*log n⌉₊,⌈2*10^10*n*log (1/η)⌉₊,?_,Nat.le_ceil _,?_⟩
  · apply le_trans _ (Nat.le_ceil _)
    linarith only [mul_le_mul_of_nonneg_left (warm_log106 H hsize hq₀ hqd)
      (show 0 ≤ 10^12*(d:ℝ)^3*ℓ^11*n by positivity)]
  apply Nat.cast_le (α:=ℝ) |>.mp
  push_cast
  have hk := Nat.ceil_lt_add_one h₁
  have hj := Nat.ceil_lt_add_one h₂
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hk.le (by norm_num)) hj.le) ?_
  linarith only [h₀,ht]

open Chain
variable {G : Network V}
theorem accurate106_of_gap {u : ℝ} (H : ScopeH50.Data (Fintype.card V) d ℓ)
    (hn : (d:ℝ)^6 ≤ Fintype.card V) (hq : 2 ≤ Fintype.card C) (hqd : Fintype.card C ≤ 2*d)
    (hm : G.fast103 C d ℓ)
    (hgap : Walk.Accuracy.gap G.uniform (G.siteLaw C u) (1/(2*10^10))) :
    G.accurate103 C d ℓ := by
  refine ⟨hm,heat_gap103 hgap,?_⟩
  obtain ⟨hstate,L,hL,hb,_,_,_,warm⟩ := hm
  let _ : Nonempty (G.State C) := hstate
  intro η he he' t ht x y
  obtain ⟨k,j,hk,hj,hkj⟩ := time106 H hn hq hqd he he' ht
  have hk' : L*Fintype.card V*
      log (Fintype.card V*log (Fintype.card C)/log (1+1/2)) ≤ (k:ℝ) := by
    by_cases h₀ : 0 ≤ log (Fintype.card V*log (Fintype.card C)/log (1+1/2))
    · exact le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)) h₀) hk
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge h₀))
      (Nat.cast_nonneg _)
  have warm' : ∀ x y : G.State C,
      |Walk.transition G.uniform (G.siteLaw C u) (k+k) x y / G.uniform y - 1| ≤ 1/2 := by
    simpa only [Walk.transition,G.step_eq] using warm (1/2) (by norm_num) k (k+k) hk' le_rfl
  have hj' : Fintype.card V*log (1/η)/(1/(2*10^10)) ≤ (j:ℝ) := by linarith only [hj]
  have out := Walk.Accuracy.additional_time G.uniform_pos G.uniform_sum (G.amp_bound _)
    hgap (by norm_num) warm' he hj' (show k+k+(k+k)+j ≤ t by omega) x y
  simpa only [Walk.transition,G.step_eq] using out

end PaperB.Network
#print axioms PaperB.Network.gap106_bound
#print axioms PaperB.Network.gap106_base
#print axioms PaperB.Network.gap106
#print axioms PaperB.Network.time106
#print axioms PaperB.Network.accurate106_of_gap
