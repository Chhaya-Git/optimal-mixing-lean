module
public import GrowLocalFrame99v103
public import RangeF50
public import Slack44

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Clear97
open Finset Real
set_option maxHeartbeats 1300000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
    {n d q : ℕ} {ℓ w K : ℝ}

/-- The off-band ratio bound implies the full lower mean estimate.
The upper mean is the only further palette condition needed here. -/
theorem frame104 (reg : ∀ x, (G.nb x).card = d) (hu : BandSimple103.good G)
    (hl : 10^12*WideFrame99.B ≤ ℓ)
    (hm : 10^10*(3*WideFrame99.B*K)^2 ≤ ℓ)
    (hq : RangeF50.Range (Fintype.card V) d (Fintype.card C) ℓ)
    (hK : 1 ≤ K)
    (hw : (Fintype.card C:ℝ)*exp (-((d:ℝ)/Fintype.card C)) ≤ K*ℓ) :
    WideFrame99.Frame G (fun _ => (univ : Finset C)) ℓ K := by
  have H := hq.data
  refine ⟨H.min,hl,hm,hK,hq.colors,?_,?_,?_,hu,?_⟩
  · rw [WideFrame99.ratio,H.log]
    refine ⟨?_,hq.ratio⟩
    have hthr : (d:ℝ)/Fintype.card C ≤ ℓ-2*log ℓ+log 2 :=
      hq.off.trans (sub_le_self _ (by norm_num))
    have he := Slack44.q_exp_ge rfl hl H.log.symm rfl (div_pos H.hd hq.hq) hthr hq.ratio
    linarith only [H.hℓ,he]
  · rw [WideFrame99.ratio,H.log]; exact hw
  · intro x; rw [reg,H.log]
  · intro y; simpa using sq_nonneg ℓ

/-- A fixed additive width gives one common upper mean constant.
The graph size is the only part of the range data involving n. -/
theorem window104 (H : ScopeH50.Data n d ℓ) (hn : (d:ℝ)^6 ≤ n)
    (hw : 0 ≤ w) (hw' : 4*w ≤ ℓ) (hq : 2 ≤ q)
    (hl : ℓ-2*log ℓ-w ≤ (d:ℝ)/q) (hu : (d:ℝ)/q ≤ RangeF50.limit ℓ) :
    RangeF50.Range n d q ℓ ∧ ℓ/2 ≤ (d:ℝ)/q ∧ 1 ≤ 2*exp w ∧
      (q:ℝ)*exp (-((d:ℝ)/q)) ≤ 2*exp w*ℓ := by
  have hp := H.hℓ
  have ho : ℓ/2 ≤ (d:ℝ)/q := by
    linarith only [hw',hl,(DensityM50.logarithm H).2,hp]
  have hq₀ := zero_lt_two.trans_le hq
  have hc : (q:ℝ)*ℓ ≤ 2*d := by
    linarith only [(le_div_iff₀ (Nat.cast_pos.mpr hq₀ : 0 < (q:ℝ))).mp ho]
  have hqd : q ≤ 2*d := by
    have hh : (q:ℝ) ≤ 2*d := (le_mul_of_one_le_right (Nat.cast_nonneg q)
      (by linarith only [H.hl] : 1 ≤ ℓ)).trans hc
    exact_mod_cast hh
  refine ⟨⟨H,hn,hq₀,hqd,hu⟩,ho,by linarith only [one_le_exp hw],?_⟩
  have hb : -((d:ℝ)/q) ≤ -ℓ+2*log ℓ+w := by linarith only [hl]
  refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hb) (Nat.cast_nonneg _)).trans ?_
  rw [exp_add,exp_add,exp_neg,H.log,two_mul,exp_add,exp_log hp]
  have hd := H.hd
  field_simp
  linarith only [hc]

end PaperB.Clear97
#print axioms PaperB.Clear97.frame104
#print axioms PaperB.Clear97.window104
