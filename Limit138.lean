module
public import Product138
public import Tail138
public import Deviation138
public import Dominated138
public import Expect138

@[expose] public section

/-! The infinite cycle product and identification of every Lipschitz test on the graph. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {d q : ℕ} {ℓ r : ℝ} {X : ℕ → Ω → ℕ}

theorem Scale.tail_pos138 (H : Scale d q ℓ r) {j : ℕ} (hj : 2 ≤ j)
    (hm : ∀ i, Measurable (X i))
    (hx : ∀ i n, μ.real {ω | X i ω = n} = pois125 (means125 d i) n) :
    ∀ᵐ ω ∂μ, HasProd (fun i => cycleFactor138 d q (i+j) (X (i+j) ω))
      (tail138 d q j (fun i => X (i+j) ω)) ∧ 0 < tail138 d q j (fun i => X (i+j) ω) := by
  obtain ⟨hp,ht,hs⟩ := H.seq138 hj hm hx
  exact positive138 hp ht hs

theorem Scale.iter138 (H : Scale d q ℓ r)
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hx : ∀ i n, μ.real {ω | X i ω = n} = pois125 (means125 d i) n)
    (f : ℝ → ℝ) (hf : ∀ x y, |f x - f y| ≤ |x-y|) :
    ∀ η : ℝ, 0 < η → ∀ᶠ k : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      |(∫ ω, truncated138 d q f k m (fun i => X (i+2) ω) ∂μ) -
      ∫ ω, f (limit138 d q X ω) ∂μ| < η := by
  obtain ⟨hp,ht,hs⟩ := H.seq138 le_rfl hm hx
  have h := seq_meas138 d q 2 hm
  obtain ⟨B,hB,hb⟩ := partial138 h (seq_indep138 d q 2 hi) hp ht hs
  let P (k : ℕ) (ω : Ω) := ∏ i ∈ range k, factorSeq138 d q 2 X i ω
  have hP (k : ℕ) : Measurable (P k) :=
    (range k).measurable_prod (fun i _ => h i)
  have hlim := (H.tail_pos138 le_rfl hm hx).mono
    (fun _ hω => hω.1.tendsto_prod_nat)
  exact dominated138 hP hB hb hlim (fun i => X (i+2)) (fun i => hm _) (factor138 d q) f hf

theorem isolation_test138 (hq : 2 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q)
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hx : ∀ i n, μ.real {ω | X i ω = n} = pois125 (means125 d i) n)
    (f : ℝ → ℝ) (hf : ∀ x y, |f x - f y| ≤ |x-y|) :
    Tendsto (graphTest136 d q f) (evenSizes115 d)
      (nhds (∫ ω, f (limit138 d q X ω) ∂μ)) :=
  graph_limit138 hq hl hb hs hm hi hx f hf
    ((scale_of_band (band135 hq hl hb).1 hl rfl rfl hb).iter138 hm hi hx f hf)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.tail_pos138
#print axioms PaperB.Overlap107.Scale.iter138
#print axioms PaperB.Overlap107.isolation_test138
