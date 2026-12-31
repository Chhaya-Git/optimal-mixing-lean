module
public import Tests100

@[expose] public section

/-! For the off-band palettes with load at least half the log degree,
one family of dyadic tests controls every palette, pinning, and ban
set. The score and grid constants are those of Program100. -/
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real EnsembleY50
set_option maxHeartbeats 1500000
variable {V : Type*} [Fintype V] {n d q N : ℕ}

def allGrid104 (G : Network V) (d N : ℕ) : Prop :=
  ∀ q, RangeF50.Range (Fintype.card V) d q (log d) → log d/2 ≤ (d:ℝ)/q →
    ambientGrid100 G (Fin q) (log d) price100
      (limit100 (Fintype.card V) d (log d)) (cutoff100 (log d)) N

theorem schedule104 (H : ScopeH50.Data n d (log d)) (hn : (d:ℝ)^6*log d ≤ n)
    (hb : price100 ≤ log (log d)) (hq : RangeF50.Range n d q (log d))
    (hlo : log d/2 ≤ (d:ℝ)/q)
    (D : GridD50.params (log d) price100 (cutoff100 (log d)) N) {j : ℕ} (hj : j ≤ N) :
    ScheduleR50.rule n q (cutoff100 (log d)) d (frozen100 n d (log d))
      (fraction100 j) (score100 (log d) j) := by
  obtain ⟨hp,hl,hk,hm,_⟩ := choose100 H.min hb
  have hB : (d:ℝ)/q ≤ log d-2*log (log d)+2 := by
    refine hq.off.trans ?_
    unfold RangeF50.limit
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  exact rung100 H.log.symm H.min hn hq.colors hlo (by linarith only [hq.ratio,H.hl]) hB hk
    (hm _ hq.ratio) hp le_rfl hl (by unfold frozen100; positivity) (extra100 H hq.size)
    (ScalesD50.one j) (D.schedule.narrow hj)
    ((mul_le_mul_of_nonneg_right (ScalesD50.mono hj) D.schedule.pos.le).trans_lt D.schedule.short)

private def tests104 (n d N : ℕ) :=
  ((range (d+1)).filter (fun q => RangeF50.Range n d q (log d) ∧ log d/2 ≤ (d:ℝ)/q))
    ×ˢ range (N+1)

private theorem card104 (H : ScopeH50.Data n d (log d)) (hn : (d:ℝ)^6*log d ≤ n)
    (D : GridD50.params (log d) price100 (cutoff100 (log d)) N) :
    (tests104 n d N).card ≤ n := by
  have hd₂ : (2:ℝ) ≤ d := by linarith only [H.hl,H.high]
  have hd₆ : (d:ℝ)+1 ≤ (d:ℝ)^6 := by
    apply le_trans _ (pow_le_pow_right₀ (by linarith only [hd₂]) (by decide : 2 ≤ 6))
    nlinarith only [hd₂]
  have hN := (dyadic_count N).trans (D.schedule.narrow (le_refl _))
  rw [tests104,card_product]
  apply le_trans (Nat.mul_le_mul_right _ (card_filter_le _ _))
  rw [card_range, card_range]
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  exact (mul_le_mul hd₆ hN (by positivity) (by positivity)).trans hn

theorem grid_prob104 (H : ScopeH50.Data (Fintype.card V) d (log d))
    (hn : (d:ℝ)^6*log d ≤ Fintype.card V) (hm : Even (Fintype.card V*d))
    (hb : price100 ≤ log (log d))
    (D : GridD50.params (log d) price100 (cutoff100 (log d)) N) :
    uniform d (fun G : Network V => Centred45.residual G d ∧ ¬allGrid104 G d N) ≤
      1/(Fintype.card V:ℝ) := by
  have hd : 16 ≤ d := by exact_mod_cast (show (16:ℝ) ≤ d by linarith only [H.hl,H.high])
  have hv : d < Fintype.card V := Nat.cast_lt.mp (show (d:ℝ) < Fintype.card V by
    nlinarith only [H.graph,H.high,H.hl])
  refine (LawM50.mono d ?_).trans ((Exposure100.family hd hv hm
    (tests104 (Fintype.card V) d N) Prod.fst (fun _ => cutoff100 (log d))
    (fun _ => frozen100 (Fintype.card V) d (log d)) (fun i => fraction100 i.2)
    (fun i => score100 (log d) i.2) ?_ ?_).trans ?_)
  · rintro G _ ⟨hs,hf⟩
    by_contra hex
    apply hf
    intro q hq hlo
    have hqd : q ≤ d := Nat.cast_le (α:=ℝ) |>.mp (by
      have ht : 1 ≤ (d:ℝ)/q := (show 1 ≤ log (d:ℝ)/2 by linarith only [H.hl]).trans hlo
      simpa using (le_div_iff₀ hq.hq).mp ht)
    refine ambient100 hs (fun j hj he => hex ⟨(q,j),?_,he⟩)
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr hqd),
      hq,hlo⟩,mem_range.mpr (Nat.lt_succ_iff.mpr hj)⟩
  · intro i hi
    exact Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp (mem_product.mp hi).1).1)
  · intro i hi
    obtain ⟨hi,hj⟩ := mem_product.mp hi
    obtain ⟨hq,hlo⟩ := (mem_filter.mp hi).2
    exact schedule104 H hn hb hq hlo D (Nat.lt_succ_iff.mp (mem_range.mp hj))
  have he : (Fintype.card V:ℝ) ≤ exp (Fintype.card V*log d) := by
    linarith only [H.hn,mul_le_mul_of_nonneg_left H.hl H.hn.le,
      add_one_le_exp ((Fintype.card V:ℝ)*log d)]
  rw [show -2*(Fintype.card V:ℝ)*log d =
      -((Fintype.card V:ℝ)*log d + Fintype.card V*log d) by ring,exp_neg,exp_add,
      ← div_eq_mul_inv,div_le_div_iff₀ (by positivity) H.hn,one_mul]
  exact mul_le_mul ((Nat.cast_le.mpr (card104 H hn D)).trans he) he H.hn.le (exp_pos _).le

end PaperB.Redraw93
#print axioms PaperB.Redraw93.schedule104
#print axioms PaperB.Redraw93.grid_prob104
