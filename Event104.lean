module
public import Setup104

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real Rare44 Independent44 Clear97 EnsembleY50
set_option maxHeartbeats 1600000
variable {V C : Type*} [Fintype V] {G : Network V} {d q m k N : ℕ}
    {ℓ K p : ℝ} {W Y U : Finset V} {x : V}

open AtomBudget50

theorem size104 (hK : 1 ≤ K) : ∃ d₀ : ℕ, 2 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
    Size104 d K ∧ 100000 ≤ log (log d) := by
  obtain ⟨d₁,h₁,hbase⟩ := large101_wide
  let A := max (10^10*(3*WideFrame99.B*K)^2)
    (max (ChooseH50.cap K radius101_wide) (2*cap reciprocal100_wide))
  let B := max (max price104 price100) (max (scale104 K ^ 100) 100000)
  refine ⟨max d₁ ⌈exp (max A (exp B))⌉₊,h₁.trans (le_max_left _ _),?_⟩
  intro d hd
  obtain ⟨ha,hb⟩ := max_le_iff.mp hd
  have hd' : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hl : max A (exp B) ≤ log (d:ℝ) := (le_log_iff_exp_le (zero_lt_one.trans hd')).mpr
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr hb))
  obtain ⟨hA,hB⟩ := max_le_iff.mp hl
  obtain ⟨hr,hs⟩ := max_le_iff.mp hA
  obtain ⟨hc,hu⟩ := max_le_iff.mp hs
  obtain ⟨hp,hg⟩ := max_le_iff.mp ((le_log_iff_exp_le (log_pos hd')).mpr hB)
  obtain ⟨hf,hj⟩ := max_le_iff.mp hp
  obtain ⟨hz,ht⟩ := max_le_iff.mp hg
  exact ⟨⟨hbase d ha,hK,hr,hc,hf,hj,hu,giant104 hK (hbase d ha).min hz⟩,ht⟩

theorem inputs_prob104 (H : ScopeH50.Data (Fintype.card V) d (log d))
    (hs : (d:ℝ)^6 ≤ Fintype.card V)
    (hm : Even (Fintype.card V*d)) (hn : (d:ℝ)^6*log d ≤ Fintype.card V)
    (S : Size104 d K) (D : GridD50.params (log d) price100 (cutoff100 (log d)) N)
    (h : uniform d (fun G : Network V => ¬(ready101_wide d G ∧ ready100 d N G)) ≤
      420023*(d:ℝ)^5*(log d)^2/Fintype.card V + BandSimple103.price (Fintype.card V) d) :
    uniform d (fun G : Network V => ¬Inputs104 G d N K) ≤
      10^111*(d:ℝ)^6/Fintype.card V := by
  have h₁ := (UnionH50.two d (fun _ h => h)).trans
    (add_le_add (base_prob104 H hm) (all_fixed_prob104 H hm S.start))
  have h₂ := (UnionH50.two d (fun _ h => h)).trans
    (add_le_add (grid_prob104 H hn hm S.dyadic D) (cover_prob104 H S.lower S.cover))
  have h₃ := (UnionH50.two d (fun _ h => h)).trans
    (add_le_add (extra_prob104 H hm hs S.giant) (Density103.probability H))
  have h₄ := (UnionH50.two d (fun _ h => h)).trans (add_le_add h h₃)
  have h₅ := (UnionH50.two d (fun _ h => h)).trans (add_le_add h₁ h₂)
  refine (UnionH50.two d ?_).trans ((add_le_add (h₄.trans (BandSimple103.final_cost H hs)) h₅).trans ?_)
  · intro G hf
    by_cases hr : ready101_wide d G ∧ ready100 d N G
    · have spec := hr.1.1.1.2.2.2.2
      by_cases hx : extra104 G K (log d)
      · by_cases hd : SparseM50.small (2*ChoicesM50.threshold (log d)) (Density103.fraction d (log d)) G
        · right
          by_cases hb : base104 d G
          · by_cases ha : allFixed104 G d
            · right
              by_cases hg : allGrid104 G d N
              · exact Or.inr fun hc => hf ⟨hr.1,S,hn,D,hb,ha,hg,hc,hx,hd⟩
              exact Or.inl ⟨spec,hg⟩
            exact Or.inl (Or.inr ⟨spec,ha⟩)
          exact Or.inl (Or.inl ⟨spec,hb⟩)
        exact Or.inl (Or.inr (Or.inr hd))
      exact Or.inl (Or.inr (Or.inl ⟨by rw [H.log]; exact spec,hr.1.2.2.2.2,hx⟩))
    exact Or.inl (Or.inl hr)
  have hd : 1 ≤ (d:ℝ) := by linarith only [H.hl,H.high]
  simp only [←add_div]
  apply div_le_div_of_nonneg_right _ H.hn.le
  linarith only [one_le_pow₀ hd (n:=6), le_self_pow₀ hd (by decide : 6 ≠ 0),
    pow_le_pow_right₀ hd (by decide : 2 ≤ 6)]

end PaperB.Redraw93
#print axioms PaperB.Redraw93.size104
#print axioms PaperB.Redraw93.inputs_prob104
