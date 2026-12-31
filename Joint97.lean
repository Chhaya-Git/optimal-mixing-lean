module
public import Index97
public import Rule97

@[expose] public section

namespace PaperB.Redraw93
open Real EnsembleY50

/-- All active palettes and grid levels are controlled on the same graph
event. The finite family is indexed by the palette size and level only. -/
theorem joint97 {V : Type*} [Fintype V] {d : ℕ} {C₀ D : ℝ}
    (hd : 1 < d) (hbig : 10^10*(1+2*choiceB) ≤ log (log d))
    (hc : 4*C₀ ≤ log (log d))
    (hm : Even (Fintype.card V*d)) (hn : (d:ℝ)^6*log d ≤ Fintype.card V)
    (hl : 10^36 ≤ log (d:ℝ)) (hsize : 4 ≤ c₃ choiceB*log d)
    (hD : 1 ≤ D)
    (hcost : exp (2*((2+4*C₀)+(3+4/c₃ choiceB)+10)) ≤ D)
    (hlog : log (32*D) ≤ log d/100)
    (P : Ladder96 (log d) (2+4*C₀))
    (hv : P.v = D/log d) (ha : ∀ j ≤ P.N, 1/((2:ℝ)^j)^50 ≤ P.a j)
    (hN : (2:ℝ)^P.N ≤ log d) :
    uniform d (fun G : Network V => ¬Good97 d C₀ P G) ≤
      420010*(d:ℝ)^5*(log d)^2/Fintype.card V := by
  let n := Fintype.card V
  let k := ⌈c₃ choiceB*log d⌉₊
  have he : (d:ℝ) = exp (log d) :=
    (exp_log (Nat.cast_pos.mpr (by omega : 0 < d))).symm
  have hk : c₃ choiceB ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hrule (i : ℕ × ℕ) (hi : i ∈ index97 d P) :
      ScheduleR50.rule n i.1 k d ((n:ℝ)/200) (P.a i.2/2) (2*P.level i.2) := by
    obtain ⟨⟨hp,hlo,hup,hB⟩,hj⟩ := (mem_index97 hl).mp hi
    obtain ⟨hk₂,_,_,hM⟩ := threshold97 (short_constant choice.1) hk hl hsize he hp hlo hup
    exact rule97 P he hl hn hp hlo hup hB hk₂ hM hD hcost hlog hv ha hN hj
  have hbound := event96 hd hbig hc hm hn (index97 d P) Prod.fst (fun _ => k)
    (fun _ => (n:ℝ)/200) (fun i => P.a i.2/2) (fun i => 2*P.level i.2)
    (index97_card P hd hn)
    (fun i hi => ((mem_index97 hl).mp hi).1.le_degree hl) hrule
  apply le_trans _ hbound
  apply prob_le
  intro G _ hbad hgood
  apply hbad
  refine ⟨hgood.1,hgood.2.1,?_⟩
  intro p hp j hj
  exact hgood.2.2 (p,j) ((mem_index97 hl).mpr ⟨hp,hj⟩)

end PaperB.Redraw93
#print axioms PaperB.Redraw93.joint97
