module
public import Initial100
public import Choose100
public import Grid100
public import Family100

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real Rare44 Independent44 Penalty87 Clear97
set_option maxHeartbeats 1500000
variable {V C : Type*} [Fintype V] {G : Network V} {d q h m : ℕ}
    {ℓ r : ℝ} {W Y Z : Finset V} {x : V}


def limit100 (n d : ℕ) (ℓ : ℝ) := ⌊(n:ℝ)/(2*(d:ℝ)*ℓ^10)⌋₊
def frozen100 (n d : ℕ) (ℓ : ℝ) : ℝ := (n:ℝ)/200 + limit100 n d ℓ + 1
def fraction100 (j : ℕ) : ℝ := 1/(ScalesD50.r j)^10
def score100 (ℓ : ℝ) (j : ℕ) : ℝ := 2/ScalesD50.price (price100/ℓ) j+5

variable {n N : ℕ}

theorem schedule100 (H : ScopeH50.Data n d (log d)) (hn : (d:ℝ)^6*log d ≤ n)
    (hb : price100 ≤ log (log d)) (hq : eligible d (log d) q)
    (D : GridD50.params (log d) price100 (cutoff100 (log d)) N) {j : ℕ} (hj : j ≤ N) :
    ScheduleR50.rule n q (cutoff100 (log d)) d (frozen100 n d (log d))
      (fraction100 j) (score100 (log d) j) := by
  obtain ⟨hp,hl,hk,hm,_⟩ := choose100 H.min hb
  have hd : 1 < d := by exact_mod_cast (show 1 < (d:ℝ) by linarith only [H.hl,H.high])
  have hq₀ := zero_lt_two.trans_le hq.1
  have hu := (compare99 H hq).2.2.2
  have hlo : log (d:ℝ)/2 ≤ (d:ℝ)/q := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hq₀)]
    linarith only [(palette95 hd H.min ⟨hq.1,hq.2.1⟩).1]
  have hB : (d:ℝ)/q ≤ log d-2*log (log d)+2 := by
    linarith only [(abs_le.mp hq.2.1).2,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hn' : (d:ℝ)^6 ≤ n :=
    (le_mul_of_one_le_right (by positivity) (by linarith only [H.hl])).trans hn
  exact rung100 H.log.symm H.min hn hq₀ hlo (by linarith only [hu,H.hl]) hB hk
    (hm _ hu) hp le_rfl hl (by unfold frozen100; positivity) (extra100 H hn')
    (ScalesD50.one j) (D.schedule.narrow hj)
    ((mul_le_mul_of_nonneg_right (ScalesD50.mono hj) D.schedule.pos.le).trans_lt D.schedule.short)

/-- A single test for each palette and dyadic index gives the estimates
for every original pinning and every subset of the neighbouring bans. -/
theorem ambient100 (hs : Centred45.residual G d)
    (h : ∀ j ≤ N, ¬ WitnessR50.Bad G (Fin q) (cutoff100 ℓ) d
      (frozen100 (Fintype.card V) d ℓ) (fraction100 j) (score100 ℓ j)) :
    ambientGrid100 G (Fin q) ℓ price100 (limit100 (Fintype.card V) d ℓ) (cutoff100 ℓ) N := by
  intro P hP _ he j hj
  have hh := h j hj
  unfold frozen100 fraction100 score100 at hh
  exact (InitialR50.transfer hs hh P hP he).trans_eq (by ring)

end PaperB.Redraw93
#print axioms PaperB.Redraw93.schedule100
#print axioms PaperB.Redraw93.ambient100
