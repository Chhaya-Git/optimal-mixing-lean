module
public import Compare99
public import Small99

@[expose] public section

noncomputable section
namespace PaperB.Clear97
open Real EnsembleY50 Redraw93

/-- A single comparison palette pays for all active palette sizes. -/
def ready99 {V : Type*} [Fintype V] (d : ℕ) (G : Network V) :=
  let ℓ := Real.log (d:ℝ)
  let Q := comparison99 d ℓ
  ready98 d 100 G ∧ ActiveZ50.Active G (Fin Q) ℓ ∧
    Nonempty (G.State (Fin (spare99 Q))) ∧ (∀ x, (G.nb x).card = d) ∧
    ScopeH50.Data (Fintype.card V) d ℓ ∧ (d:ℝ)^6 ≤ Fintype.card V

private theorem active_cost99 {n d : ℕ} {ℓ : ℝ} (H : ScopeH50.Data n d ℓ) :
    exp (-((n:ℝ)*ℓ/200)) ≤ (d:ℝ)^2/n := by
  have he : (n:ℝ) ≤ exp ((n:ℝ)*ℓ/200) := by
    linarith only [H.hn, mul_le_mul_of_nonneg_left H.hl H.hn.le,
      add_one_le_exp ((n:ℝ)*ℓ/200)]
  rw [exp_neg,inv_eq_one_div,div_le_div_iff₀ (exp_pos _) H.hn,one_mul]
  exact he.trans (le_mul_of_one_le_left (exp_pos _).le
    (one_le_pow₀ (by linarith only [H.hl,H.high])))

theorem event99 : ∃ d₀ : ℕ, 2 ≤ d₀ ∧
    ∀ (d : ℕ), d₀ ≤ d → ∀ (V : Type*) [Fintype V],
    Even (Fintype.card V*d) → (d:ℝ)^6*Real.log d ≤ Fintype.card V →
    EnsembleY50.uniform d (fun G : Network V => ¬ ready99 d G) ≤
      420015*(d:ℝ)^5*(Real.log d)^2/Fintype.card V := by
  obtain ⟨d₁,h₁,hbase⟩ := section9_stage (by norm_num : (0:ℝ) ≤ 100)
  refine ⟨max d₁ ⌈exp (10^36)⌉₊,h₁.trans (le_max_left _ _),?_⟩
  intro d hd V _ hm hn
  obtain ⟨hd₁,hd₂⟩ := max_le_iff.mp hd
  have hd' : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hpos := zero_lt_one.trans hd'
  have hl : 10^36 ≤ log (d:ℝ) := (le_log_iff_exp_le hpos).mpr
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr hd₂))
  have hl' : 1 ≤ log (d:ℝ) := by linarith only [hl]
  have hs : (d:ℝ)^6 ≤ Fintype.card V :=
    (le_mul_of_one_le_right (by positivity) hl').trans hn
  have H : ScopeH50.Data (Fintype.card V) d (log d) :=
    ⟨hl,exp_log hpos,(pow_le_pow_right₀ hd'.le (by decide : 2 ≤ 6)).trans hs⟩
  let Q := comparison99 d (log d)
  have hQ := range99 H hs
  have hQ' : RangeF50.Range (Fintype.card V) d (Fintype.card (Fin Q)) (log d) := by
    simpa only [Q,Fintype.card_fin] using hQ
  let E (G : Network V) := (Centred45.residual G d ∧ ¬ActiveZ50.Active G (Fin Q) (log d)) ∨
    ¬(Centred45.residual G d → Nonempty (G.State (Fin (spare99 Q))))
  have hE : uniform d E ≤ (d:ℝ)^2/Fintype.card V + (d:ℝ)^2/Fintype.card V := by
    refine (UnionH50.two d ?_).trans (add_le_add
      ((ProbabilityZ50.probability hQ' hm).trans (active_cost99 H)) (small99_bound hQ hm))
    exact fun _ h => h
  have hfail := add_le_add (hbase d hd₁ V hm hn) hE
  refine le_trans (prob_le (Q:=fun G => ¬ready98 d 100 G ∨ E G) ?_)
    (le_trans (UnionH50.two d ?_) (hfail.trans ?_))
  · intro G hr hf
    by_cases h : ready98 d 100 G
    · right
      have hspec := h.2.2.2.2
      by_cases ha : ActiveZ50.Active G (Fin Q) (log d)
      · exact Or.inr fun hc => hf ⟨h,ha,hc hspec,hr,H,hs⟩
      exact Or.inl ⟨hspec,ha⟩
    exact Or.inl h
  · exact fun _ h => h
  · rw [← add_div,← add_div]
    apply div_le_div_of_nonneg_right _ H.hn.le
    have hpow : (d:ℝ)^2 ≤ (d:ℝ)^5*(log d)^2 :=
      (pow_le_pow_right₀ hd'.le (by decide : 2 ≤ 5)).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl'))
    linarith only [hpow]

end PaperB.Clear97
#print axioms PaperB.Clear97.ready99
#print axioms PaperB.Clear97.event99
