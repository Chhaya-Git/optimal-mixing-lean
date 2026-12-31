module
public import Main149

@[expose] public section

/-! Persistence of the colour at one site when single-site heat bath starts
in the uniform distribution. The graph need not be connected or regular. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Flags Flags.Secant
set_option maxHeartbeats 1500000

variable {V : Type} [Fintype V] {G : Network V} {q : ℕ}

private theorem one_colour151 (hn : 1 < Fintype.card V) (hq : 2 ≤ q)
    (he : Nonempty (G.State (Fin q))) (v : V) (k : ℕ) (i : Fin q) :
    (1-1/(Fintype.card V:ℝ))^k * (1/(q:ℝ)*(1-1/(q:ℝ))) ≤
      ∑ x : G.State (Fin q), if x.val v = i then
        G.uniform x * G.heat^[k] (fun y => test143 v i y - 1/(q:ℝ)) x else 0 := by
  let p := 1/(q:ℝ)
  let f (s : G.State (Fin q)) := test143 v i s - p
  have hmarg : (∑ s : G.State (Fin q), G.uniform s * test143 v i s) = p :=
    marginal143 he v i
  have hp : 0 < p := by
    have hq' : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    exact one_div_pos.mpr hq'
  have hq' : (1:ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hlt : p < 1 := (div_lt_iff₀ (by linarith : (0:ℝ) < q)).mpr (by linarith)
  have h0 : (∑ s, G.uniform s * f s) = 0 := by
    simp only [f,mul_sub,sum_sub_distrib,hmarg,←sum_mul,G.uniform_sum,one_mul,sub_self]
  have hmass : mass G.uniform f = p*(1-p) := by
    have heq (s : G.State (Fin q)) : (f s)^2 = test143 v i s * (1-2*p) + p^2 := by
      unfold f test143
      split <;> ring
    simp only [mass,tot,heq,mul_add,←mul_assoc,sum_add_distrib,←sum_mul,hmarg,G.uniform_sum]
    ring
  have hp' : 0 < mass G.uniform f := hmass.symm ▸ mul_pos hp (sub_pos.mpr hlt)
  have hn' : (1:ℝ) < Fintype.card V := by exact_mod_cast hn
  have hρ : 0 < 1 - 1/(Fintype.card V:ℝ) :=
    sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < (Fintype.card V:ℝ))).2 (by linarith))
  have hv : 0 < Fintype.card V := by omega
  have h := power142 hv f hp' hρ (site_estimate142 hv v f
    (fun s t e => by simp only [f,test143,e])) k
  rw [hmass] at h
  apply h.trans_eq
  have hz := (stationary139 hv k f).trans h0
  rw [pair]
  change (∑ x, G.uniform x * (G.heat^[k] f x * (test143 v i x - p))) =
    ∑ x, if x.val v = i then G.uniform x * G.heat^[k] f x else 0
  simp only [mul_sub,←mul_assoc,sum_sub_distrib,←sum_mul,hz,zero_mul,sub_zero]
  exact sum_congr rfl fun x _ => by simp only [test143,mul_ite,mul_one,mul_zero]

/-- The excess matching probability retains at least the initial
probability of a mismatch times the chance of avoiding the site. -/
theorem site_sharp151 (hn : 1 < Fintype.card V) (hq : 2 ≤ q)
    (he : Nonempty (G.State (Fin q))) (v : V) (k : ℕ) :
    (1-1/(Fintype.card V:ℝ))^k * (1-1/(q:ℝ)) ≤
      ∑ x : G.State (Fin q), G.uniform x * G.heat^[k]
        (fun y => (if y.val v = x.val v then (1:ℝ) else 0) - 1/(q:ℝ)) x := by
  have h := sum_le_sum (s:=univ) fun i _ => one_colour151 hn hq he v k i
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_comm] at h
  have hq' : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  rw [mul_left_comm (q:ℝ),←mul_assoc (q:ℝ),mul_div_cancel₀ _ hq'.ne',one_mul] at h
  simpa only [sum_ite_eq,mem_univ,ite_true,test143] using h

theorem site151 (hn : 1 < Fintype.card V) (hq : 2 ≤ q)
    (he : Nonempty (G.State (Fin q))) (v : V) (k : ℕ) :
    (1-1/(Fintype.card V:ℝ))^k / 2 ≤
      ∑ x : G.State (Fin q), G.uniform x * G.heat^[k]
        (fun y => (if y.val v = x.val v then (1:ℝ) else 0) - 1/(q:ℝ)) x := by
  apply le_trans _ (site_sharp151 hn hq he v k)
  rw [div_eq_mul_one_div]
  have hn' : (1:ℝ) < Fintype.card V := by exact_mod_cast hn
  have hρ : 0 < 1 - 1/(Fintype.card V:ℝ) :=
    sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < (Fintype.card V:ℝ))).2 (by linarith))
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hρ.le k)
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) hq']

end PaperB.Overlap107
#print axioms PaperB.Overlap107.site_sharp151
#print axioms PaperB.Overlap107.site151
