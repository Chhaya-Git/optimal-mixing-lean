module
public import Fixed104

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Real RangeF50 EnsembleY50 Rare44
set_option maxHeartbeats 1500000
variable {n q d m N : ℕ} {ℓ : ℝ} {V : Type*} [Fintype V]

def fixed104 (G : Network V) (q m : ℕ) (ℓ : ℝ) : Prop :=
  ∀ P : PlanE50.Plan G (Fin q), P.pins.card ≤ m → P.extra ⊆ G.nb P.mark →
    mass (P.brief (threshold ℓ)) ≤ 99/100 * Fintype.card V →
    mass (BoundsE50.rare P (threshold ℓ) (2 * cutoff100 ℓ)) ≤ (Fintype.card V:ℝ)/500

/-- The first exposure can be paid for without assuming the global
poor-list event. Its local mass assumption suffices for each plan. -/
theorem fixed_prob104 (H : RangeF50.Range (Fintype.card V) d q ℓ)
    (hlo : ℓ/2 ≤ (d:ℝ)/q) (hb : price104 ≤ log ℓ)
    (hm : (m:ℝ) ≤ Fintype.card V/(2*(d:ℝ)*ℓ^10)) (hev : Even (Fintype.card V*d)) :
    uniform d (fun G : Network V => Centred45.residual G d ∧ ¬ fixed104 G q m ℓ) ≤
      exp (-2*Fintype.card V*log d) := by
  have H' : RangeF50.Range (Fintype.card V) d (Fintype.card (Fin q)) ℓ :=
    by simpa only [Fintype.card_fin] using H
  have hl' : ℓ/2 ≤ (d:ℝ)/Fintype.card (Fin q) := by simpa only [Fintype.card_fin]
  have D := off104 H' hl' hb hm
  obtain ⟨hd,hn⟩ := Network.admissible_degree D H.data.log
  have hq := D.order
  rw [H.data.log] at hq
  refine le_trans (prob_le ?_) (Exposure100.regular (C:=Fin q) hd hn hev
    (Nat.cast_le.mp hq) (rule104 H' hl' hb hm))
  rintro G _ ⟨hr,h⟩
  by_contra htest
  apply h
  intro P hp _ ht
  exact (InitialR50.transfer hr htest P hp ht).trans_eq (by ring)

theorem fixed_schedule104 (H : RangeF50.Range n d q ℓ) (hn : (d:ℝ)^6*ℓ ≤ n)
    (hlo : ℓ/2 ≤ (d:ℝ)/q) (hb : price104 ≤ log ℓ) (hp : price100 ≤ log ℓ)
    (D : GridD50.params ℓ price100 (cutoff100 ℓ) N) :
    ScheduleR50.Schedule n q (limit100 n d ℓ) (threshold ℓ) (cutoff100 ℓ) N
      d (99/100) ℓ price100 := by
  have hd := H.data.hd
  have hl := H.data.hℓ
  have hm : (limit100 n d ℓ:ℝ) ≤ n/(2*(d:ℝ)*ℓ^10) := Nat.floor_le (by positivity)
  have P := off104 H hlo hb hm
  have horder := ThresholdK50.order P
  have hfloor := ThresholdK50.floor P
  rw [level104] at horder hfloor
  refine ⟨by linarith only [H.data.high,H.data.hl],P.order.trans_eq H.data.log,by norm_num,
    horder,hfloor,P.palette,rule104 H hlo hb hm,?_⟩
  intro j hj
  obtain ⟨h₁,h₂,hk,hM,_⟩ := choose100 H.data.min hp
  have hB : (d:ℝ)/q ≤ ℓ-2*log ℓ+2 := by
    exact H.off.trans (by unfold RangeF50.limit
                          linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])
  exact rung100 H.data.log.symm H.data.min hn H.colors hlo (by linarith only [H.ratio,hl])
    hB hk (hM _ H.ratio) h₁ le_rfl h₂ (by positivity) (extra100 H.data H.size)
    (ScalesD50.one j) (D.schedule.narrow hj)
    ((mul_le_mul_of_nonneg_right (ScalesD50.mono hj) D.schedule.pos.le).trans_lt D.schedule.short)

theorem bounds_prob104 (H : RangeF50.Range (Fintype.card V) d q ℓ)
    (hn : (d:ℝ)^6*ℓ ≤ Fintype.card V) (hlo : ℓ/2 ≤ (d:ℝ)/q)
    (hb : price104 ≤ log ℓ) (hp : price100 ≤ log ℓ) (hev : Even (Fintype.card V*d))
    (D : GridD50.params ℓ price100 (cutoff100 ℓ) N) :
    uniform d (fun G : Network V => RandomR50.failure G (Fin q) (limit100 (Fintype.card V) d ℓ)
      (threshold ℓ) (cutoff100 ℓ) N d (99/100) ℓ price100) ≤
      ((N:ℝ)+2)/(d:ℝ)^(2*Fintype.card V) := by
  have hd : 16 ≤ d := by exact_mod_cast (show (16:ℝ) ≤ d by
    linarith only [H.data.hl,H.data.high])
  have hv : d < Fintype.card V := Nat.cast_lt.mp (show (d:ℝ) < Fintype.card V by
    nlinarith only [H.data.graph,H.data.high,H.data.hl])
  let _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  apply Network.regular_exposure hd hv hev
  rw [Fintype.card_fin]
  exact fixed_schedule104 H hn hlo hb hp D

end PaperB.Redraw93
#print axioms PaperB.Redraw93.fixed_prob104
#print axioms PaperB.Redraw93.fixed_schedule104
#print axioms PaperB.Redraw93.bounds_prob104
