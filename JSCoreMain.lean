module
public import JSCoreSaving

@[expose] public section

/-! Reduction of the second input in Upper150 to balanced classes with no small pool. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107.JSCore
open Real Finset SlotsBF50 GraphBM50 EnsembleY50 Filter
set_option maxHeartbeats 850000

variable {q n m d : ℕ} {c : ℝ}

lemma bound_all {V I : Type} [Fintype V] [Fintype I] {P : Network V → (V → I) → Prop}
    {B : ℝ} (h : ∀ f : V → I, uniform d (fun G : Network V => P G f) ≤ B) :
    graphMean115 d P ≤ (Fintype.card I:ℝ)^Fintype.card V * B := by
  unfold graphMean115
  refine (sum_le_sum (s:=univ) (fun f _ => h f)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fun,nsmul_eq_mul,Nat.cast_pow]

theorem mean_bound (hd : 0 < d) (hz : coreZone150 d q) (hn : 4*(d+1) ≤ n)
    (h : n*d = 2*m) (hc : c ≤ 1/64)
    (hr : ∀ f : Fin n → Fin q, balanced (fraction d q) (classes f) →
    prob (fun e : Deals (Fin n) d m => simpleBad f e ∧ routine (fraction d q) f e) ≤
    prob (d:=d) (m:=m) (succeeds (· ≠ ·) f) * exp (-(n:ℝ)*(c*penalty150 d q))) :
    graphMean115 d (bad150 q n) ≤
      (exp (4*(d:ℝ)^2+(q:ℝ))*((q:ℝ)^2+1)) * (loss115 0 q (2*d) n *
      exp ((n:ℝ)*(allRate148 d q - c*penalty150 d q))) := by
  have hq := hz.1
  have hq' : 1 < (q:ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hp : 0 < 1-1/(q:ℝ) := sub_pos.mpr ((div_lt_one (by positivity)).mpr hq')
  have hm' : (n:ℝ)*d = 2*m := by exact_mod_cast h
  refine (bound_all (P:=bad150 q n) (fun f => single_bad hd hz hn h hc f (hr f))).trans_eq ?_
  rw [Fintype.card_fin,Fintype.card_fin,budget148 h,exp_add,allRate148,mul_sub,exp_sub,
    mul_add (n:ℝ),exp_add]
  rw [←mul_assoc (n:ℝ) ((d:ℝ)/2),show (n:ℝ)*((d:ℝ)/2) = m by linarith only [hm'],
    exp_nat_mul,exp_log (by positivity),exp_nat_mul,exp_log hp,neg_mul,exp_neg]
  ring

theorem saving_of_residual (hd : 0 < d) (hz : coreZone150 d q) (hc : c ≤ 1/64)
    (H : residual c d q) : saving150 c d q := by
  intro r hr
  have ht := ((loss_decay115 0 q (2*d) (sub_pos.mpr hr)).const_mul
    (exp (4*(d:ℝ)^2+(q:ℝ))*((q:ℝ)^2+1))).mono_left (evenSizes115.le d)
  rw [mul_zero] at ht
  filter_upwards [H, even_eventually125 d,
    (eventually_ge_atTop (4*(d+1))).filter_mono (evenSizes115.le d),
    ht.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with n h he hn hb
  obtain ⟨m,hm⟩ := he
  rw [←two_mul] at hm
  refine (mean_bound hd hz hn hm hc (h m hm)).trans ?_
  refine le_trans ?_ (mul_le_of_le_one_left (exp_pos ((n:ℝ)*r)).le hb.le)
  rw [mul_assoc _ _ (exp ((n:ℝ)*r)), mul_assoc _ _ (exp ((n:ℝ)*r)), ←exp_add]
  rw [show -(n:ℝ)*(r-(allRate148 d q-c*penalty150 d q)) + ↑n*r =
    ↑n*(allRate148 d q-c*penalty150 d q) by ring]

end PaperB.Overlap107.JSCore
#print axioms PaperB.Overlap107.JSCore.saving_of_residual
