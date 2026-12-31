module
public import Simple136

@[expose] public section

/-! The simple-pairing masses are the zero cells of the first two
cycle coordinates for the ordinary and the planted law. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real Filter
set_option maxHeartbeats 1600000

variable {d q : ℕ} {ε : ℝ}

def selectedMass136 (d : ℕ) (P : ∀ n, space125 d n → ℝ) (n : ℕ) :=
  ∑ σ, if simple125 d n σ then P n σ else 0

def simpleLimit136 (a : ℕ → ℝ) := exp (-a 0 - a 1)

theorem simple_pos136 (a : ℕ → ℝ) : 0 < simpleLimit136 a := exp_pos _

theorem simple_cell136 (P : ∀ n, space125 d n → ℝ) {n : ℕ} (h : Even (n*d)) :
    selectedMass136 d P n = atom125 (P n) (prefix125 (counts127 d) 2 n) 0 := by
  refine sum_congr rfl fun σ _ => ?_
  have he : simple125 d n σ ↔ prefix125 (counts127 d) 2 n σ = 0 := by
    rw [simple136 d n h σ]
    constructor
    · rintro ⟨h₀,h₁⟩
      funext i
      fin_cases i
      · exact h₀
      exact h₁
    exact fun ht => ⟨congrFun ht 0,congrFun ht 1⟩
  by_cases hs : simple125 d n σ
  · rw [ite_eq_left hs,ite_eq_left (he.mp hs)]
  rw [ite_eq_right hs,ite_eq_right (mt he.mpr hs)]

theorem simple_limit136 (a : ℕ → ℝ) :
    law125 a (0 : Fin 2 → ℕ) = simpleLimit136 a := by
  rw [law125,Fin.prod_univ_two]
  simp [pois125,simpleLimit136,sub_eq_add_neg,exp_add]

theorem ordinary136 {P : ∀ n, space125 d n → ℝ} {a : ℕ → ℝ}
    (h : ordinary125 (evenSizes115 d) P (counts127 d) a) :
    Tendsto (selectedMass136 d P) (evenSizes115 d) (nhds (simpleLimit136 a)) := by
  rw [←simple_limit136]
  apply (h 2 0).congr'
  filter_upwards [even_eventually125 d] with n hn
  exact (simple_cell136 P hn).symm

theorem plain136 (hd : 0 < d) :
    Tendsto (selectedMass136 d (pairLaw125 d)) (evenSizes115 d)
      (nhds (simpleLimit136 (means125 d))) := by
  exact ordinary136 (ordinary_of126 (Eventually.of_forall fun _ => (uniform_law125 _).nn)
    (ordinary129 hd))

theorem weighted136 {P X : ∀ n, space125 d n → ℝ} {a t : ℕ → ℝ}
    (h : weighted125 (evenSizes115 d) P X (counts127 d) a t) :
    Tendsto (selectedMass136 d (shifted126 P X)) (evenSizes115 d)
      (nhds (simpleLimit136 (meanShift126 a t))) := by
  apply ordinary136
  intro k x
  unfold meanShift126
  rw [planted126]
  exact h k x

theorem planted136 (hq : 3 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      Tendsto (selectedMass136 d (plantedLaw126 d q ε)) (evenSizes115 d)
        (nhds (simpleLimit136 (plantedMeans126 d q))) := by
  obtain ⟨δ,hδ,h⟩ := planted131 hq hl hb hs
  refine ⟨δ,hδ,fun ε he hε => ordinary136 (ordinary_of126 ?_ (h ε he hε))⟩
  exact Eventually.of_forall fun n σ =>
    mul_nonneg ((uniform_law125 _).nn σ) (normalized_nn126 d q ε n σ)

theorem relative136 (hq : 3 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      Tendsto (fun n => selectedMass136 d (plantedLaw126 d q ε) n /
        selectedMass136 d (pairLaw125 d) n) (evenSizes115 d)
        (nhds (exp (-(means125 d 0 * biases125 d q 0) - means125 d 1 * biases125 d q 1))) := by
  obtain ⟨δ,hδ,h⟩ := planted136 hq hl hb hs
  have hd : 0 < d := by have := spare114 hq hl hb; omega
  refine ⟨δ,hδ,?_⟩
  intro ε he hε
  have ht := (h ε he hε).div (plain136 hd) (simple_pos136 _).ne'
  rw [simpleLimit136,simpleLimit136,←exp_sub] at ht
  simp only [plantedMeans126,meanShift126] at ht
  convert ht using 3
  ring

end PaperB.Overlap107
#print axioms PaperB.Overlap107.simple_pos136
#print axioms PaperB.Overlap107.simple_cell136
#print axioms PaperB.Overlap107.simple_limit136
#print axioms PaperB.Overlap107.ordinary136
#print axioms PaperB.Overlap107.plain136
#print axioms PaperB.Overlap107.weighted136
#print axioms PaperB.Overlap107.planted136
#print axioms PaperB.Overlap107.relative136
