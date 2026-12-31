module
public import Zero136
public import Graph136
public import Main135

@[expose] public section

/-! The limiting exponential normalization of the first moment on
simple labelled graphs. Simplicity introduces the ratio of the two
zero-cycle probabilities. The balance restriction is removed in mean. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Filter Finset SlotsBF50 GraphBM50
set_option maxHeartbeats 1900000

variable {d q n : ℕ} {ε : ℝ}

theorem selected_full136 (hn : Even (n*d))
    (hm : 0 < moment118 (deal125 hn) q ε 1)
    (hp : 0 < selectedMass136 d (pairLaw125 d) n) (s : ℝ) :
    s * moment118 (deal125 hn) q ε 1 *
      (selectedMass136 d (plantedLaw126 d q ε) n / selectedMass136 d (pairLaw125 d) n) +
    (s * (∑ σ, if simple125 d n σ then pairLaw125 d n σ *
      (Y115 q (network (source ((deal125 hn).trans σ))) -
       Z115 q ε (network (source ((deal125 hn).trans σ)))) else 0)) /
      selectedMass136 d (pairLaw125 d) n =
    graphMean136 d (fun G : Network (Fin n) => s * Y115 q G) := by
  rw [←mul_div_assoc,←add_div,div_eq_iff hp.ne',mul_comm _ (selectedMass136 d (pairLaw125 d) n)]
  change _ = simpleMass136 d n * graphMean136 d (fun G : Network (Fin n) => s * Y115 q G)
  rw [←graph136 hn,selectedMass136,mul_sum,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun σ _ => ?_
  by_cases hs : simple125 d n σ
  · rw [ite_eq_left hs,ite_eq_left hs,ite_eq_left hs]
    rw [simple125,dite_eq_left hn] at hs
    have hc := clean_eq124 (deal125 hn) σ q ε hs
    rw [cleanCount124,ite_eq_left hs] at hc
    simp only [plantedLaw126,shifted126,shift125,normalized125,dite_eq_left hn,hc]
    field_simp
    ring
  simp [hs]

theorem mean136 (hq : 2 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q) :
    Tendsto (fun n => graphMean136 d (fun G : Network (Fin n) =>
      exp (-((n:ℝ)*Draw84.rate d q)) * Y115 q G)) (evenSizes115 d)
      (nhds (first134 d q *
        exp (-(means125 d 0 * biases125 d q 0) - means125 d 1 * biases125 d q 1))) := by
  have hq' := (band135 hq hl hb).1
  have H := scale_of_band hq' hl rfl rfl hb
  obtain ⟨δ,hδ,hr⟩ := relative136 hq' hl hb hs
  have hF := H.first_balanced135 hδ
  have hP := plain136 H.params117.2.2.1
  have ht := (hF.mul (hr δ hδ le_rfl)).add
    ((H.simple_gap135 hδ).div hP (simple_pos136 _).ne')
  rw [zero_div,add_zero] at ht
  apply ht.congr'
  filter_upwards [even_eventually125 d,hF.eventually (lt_mem_nhds H.first134_pos),
    hP.eventually (lt_mem_nhds (simple_pos136 _))] with n hn hm hp
  rw [dite_eq_left hn] at hm
  simp only [Pi.div_apply,dite_eq_left hn]
  exact selected_full136 hn (pos_of_mul_pos_right hm (exp_pos _).le) hp _

end PaperB.Overlap107
#print axioms PaperB.Overlap107.selected_full136
#print axioms PaperB.Overlap107.mean136
