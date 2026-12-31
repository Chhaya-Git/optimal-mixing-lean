module
public import JSRateTiny
public import JSStrict

@[expose] public section

/-!
The lower-palette result used in Paper B. The proof of the restricted
Jenssen–Schiller conclusion uses their empty-core method and a separate
bound on pairs of isolated colourings. It needs no theorem giving a
lower bound on the number of all proper colourings.
-/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Filter Results110 EnsembleY50
set_option maxHeartbeats 1900000

theorem residual157 : ∀ᶠ d : ℕ in atTop, residualInput d := by
  filter_upwards [(Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (10^36:ℝ))] with d hl
  intro q hq
  rcases le_or_gt ((q:ℝ)*allRate148 d q) 32 with h|h
  · exact tiny157 hl hq h
  exact upper150 (deepFrozen157 hl hq h)

/-- Simultaneous over the whole smaller-palette interval, including the boundary. -/
theorem below157 : ∀ᶠ d : ℕ in atTop, likely137 d (below140 d) :=
  residualSuffices residual157

/-- The precise premise used by the earlier fixed-degree development. -/
theorem reduced157 : ∀ᶠ d : ℕ in atTop, likely137 d (reduced148 d) := by
  filter_upwards [below157] with d h
  exact h.mono (Eventually.of_forall fun _ _ hh q hq _ _ hf => hh q hq hf)

theorem extension157 {A δ : ℝ} (ha : 0 ≤ A) (hδ : 0 < δ) :
    ∀ᶠ d : ℕ in atTop, ∃ a b, endpoints140 d a b ∧
      ∀ γ : ℝ, 0 < γ → likely137 d (fun n G =>
        joint152 A δ γ d a b n G ∧ full140 d a b n G ∧
          ∀ q ≤ a, feasible140 G q → stuck152 G q) :=
  extension152 ha hδ reduced157

/-- A single event for all rapid palettes. -/
def above157 {n : ℕ} (d b : ℕ) (G : Network (Fin n)) : Prop :=
  (∀ q ≥ b, mixes139 G d q ∧ optimum151 G d q) ∧
  ∀ q ≥ b, q ≤ 2*d → LS G d q ∧ ET G d q

theorem above_of157 {n d a b : ℕ} {G : Network (Fin n)}
    (e : endpoints140 d a b) (h : fast151 0 1 n d G) : above157 d b G := by
  constructor
  · intro q hq
    have hu : Q d q ∨ 2*d < q := (le_or_gt q (2*d)).imp_left (e.rapid q hq)
    exact ⟨h.1.2.2.2 q hu,h.2.1 q hu⟩
  · intro q hq hu
    have H := h.1.2.2.1.1.1 q (e.rapid q hq hu)
    exact ⟨H.2.2.1,H.2.2.2.1⟩

/-- The same upper conclusion holds uniformly for growing degrees. -/
theorem growing157 :
    ∃ D : ℕ, 16 ≤ D ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ,
      N ≤ n → ∀ d : ℕ, D ≤ d → Even (n*d) → (d:ℝ)^6*log d ≤ n →
        ∃ a b, endpoints140 d a b ∧
          1-ε ≤ uniform d (fun G : Network (Fin n) => above157 d b G) := by
  obtain ⟨D,hD,H⟩ := growing151 (A:=0) (δ:=1) le_rfl zero_lt_one
  obtain ⟨D',hD'⟩ := eventually_atTop.1 ((tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop (10^36:ℝ)))
  refine ⟨max D D',by omega,fun ε he => ?_⟩
  obtain ⟨N,hN⟩ := H ε he
  refine ⟨N,fun n hn d hd hp hu => ?_⟩
  obtain ⟨a,b,e⟩ := endpoints_exist140 (d:=d) (hD' d (by omega))
  exact ⟨a,b,e,(hN n hn d (by omega) hp hu).trans (umono135 d (fun _ => above_of157 e))⟩

/-- Translate the rounded lower endpoint on page 2 into the isolation test. -/
theorem passes157 {d a b q : ℕ} (hl : 10^36 ≤ log (d:ℝ)) (e : endpoints140 d a b)
    (hq : ⌈(d:ℝ)/(log d - 2*log (log d) + log 2 + 1/10)⌉₊ ≤ q)
    (ha : q ≤ a) : positive137 d q := by
  let u := log (d:ℝ) - 2*log (log d) + log 2 + 1/10
  obtain ⟨hp,_,ht⟩ := ceiling140 (u:=u) hl (by rw [add_sub_cancel_left]; norm_num)
  have hc : 0 < (⌈(d:ℝ)/u⌉₊:ℝ) := by exact_mod_cast (show 0 < ⌈(d:ℝ)/u⌉₊ by omega)
  have h₁ := div_le_div_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) d) hc (Nat.cast_le.mpr hq)
  have h₂ := div_le_div_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) d)
    (hc.trans_le (Nat.cast_le.mpr hq)) (Nat.cast_le.mpr ha)
  apply e.pos q ⟨hp.trans hq,abs_le.mpr ?_⟩ ha
  unfold u at ht
  constructor
  · linarith only [h₂,(abs_le.mp e.lower.1.2.1).1]
  linarith only [h₁,ht]

/-- Even in an exceptional degree, the same graph has a first connected
feasible palette c and all larger feasible palettes are connected. The
result allows both values of c when b = a + 2. -/
theorem transition157 :
    ∀ᶠ d : ℕ in atTop, ∃ a b, endpoints140 d a b ∧
      likely137 d (fun n G =>
        feasible140 G a ∧
        (∀ q ≤ a, feasible140 G q → components140 G q ∧ stuck152 G q) ∧
        (∀ q ≥ ⌈(d:ℝ)/(log d - 2*log (log d) + log 2 + 1/10)⌉₊, q ≤ a →
          exp ((n:ℝ) * (exp (-(log (d:ℝ))^2/10)/2)) < Y115 q G) ∧
        above157 d b G ∧
        ∃ c : ℕ, (c = a+1 ∨ c = b) ∧
          IsLeast {q | feasible140 G q ∧ linked140 G q} c ∧
          ∀ q, feasible140 G q → (linked140 G q ↔ c ≤ q)) := by
  filter_upwards [extension157 (A:=0) (δ:=1) le_rfl zero_lt_one,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (10^36:ℝ))] with d h hl
  obtain ⟨a,b,e,h⟩ := h
  let γ := exp (-(log (d:ℝ))^2/10)/2
  have hp : 0 < γ := by unfold γ; positivity
  refine ⟨a,b,e,(h γ hp).mono (Eventually.of_forall ?_)⟩
  rintro n G ⟨hj,⟨ha,hc,_,c,he,hf,hlink⟩,hs⟩
  refine ⟨ha,fun q hq hv => ⟨hc q hq hv,hs q hq hv⟩,
    ?_,above_of157 e hj.2.1,c,he,
    ⟨⟨hf,(hlink _ hf).mpr le_rfl⟩,fun q hh => (hlink q hh.1).mp hh.2⟩,hlink⟩
  intro q hq hu
  have ht := passes157 hl e hq hu
  obtain ⟨hn,hv,_⟩ := hj.1.2.1 q ht
  apply (Real.lt_log_iff_exp_lt (by exact lt_of_le_of_ne (by unfold Y115; positivity) hn.symm)).mp
  have hs : 2*γ ≤ Draw84.rate d q := by unfold γ; linarith only [ht.2.2]
  change (n:ℝ)*γ < _
  linarith only [(abs_lt.mp hv).1,mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) n)]

/-- For nonexceptional degrees the tests determine the first palette exactly. -/
theorem first157 :
    ∀ᶠ d : ℕ in atTop, ¬exceptional140 d →
    ∃ a : ℕ, IsGreatest {q | wins153 d q} a ∧ likely137 d (fun n G =>
      terminalTest153 d a n G ∧
      IsLeast {q | feasible140 G q ∧ linked140 G q} (a+1) ∧
      ∀ q, feasible140 G q → (linked140 G q ↔ a+1 ≤ q)) :=
  first153 reduced157

end PaperB.Overlap107
#print axioms PaperB.Overlap107.main153
#print axioms PaperB.Overlap107.Peel.saving157
#print axioms PaperB.Overlap107.tiny157
#print axioms PaperB.Overlap107.strictCriterion157
#print axioms PaperB.Overlap107.deepMany157
#print axioms PaperB.Overlap107.residual157
#print axioms PaperB.Overlap107.below157
#print axioms PaperB.Overlap107.reduced157
#print axioms PaperB.Overlap107.extension157
#print axioms PaperB.Overlap107.growing157
#print axioms PaperB.Overlap107.passes157
#print axioms PaperB.Overlap107.transition157
#print axioms PaperB.Overlap107.first157
