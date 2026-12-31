module
public import Tests100

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real Rare44 Independent44 Penalty87 Clear97
set_option maxHeartbeats 1500000
variable {V C : Type*} [Fintype V] {G : Network V} {d q h m : ℕ}
    {ℓ r : ℝ} {W Y Z : Finset V} {x : V}

open EnsembleY50

def ready100 (d N : ℕ) (G : Network V) := ready99 d G ∧
  ∀ q, eligible d (log d) q →
    ambientGrid100 G (Fin q) (log d) price100
      (limit100 (Fintype.card V) d (log d)) (cutoff100 (log d)) N

theorem event100 : ∃ d₀ : ℕ, 2 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
    10^10*(1+2*choiceB) ≤ log (log d) ∧
    ∃ N, GridD50.params (log d) price100 (cutoff100 (log d)) N ∧
      ∀ (V : Type*) [Fintype V], Even (Fintype.card V*d) →
      (d:ℝ)^6*log d ≤ Fintype.card V →
      uniform d (fun G : Network V => ¬ ready100 d N G) ≤
        420016*(d:ℝ)^5*(log d)^2/Fintype.card V := by
  obtain ⟨d₁,h₁,hbase⟩ := event99
  let L := max (10^36) (exp (max price100 (10^10*(1+2*choiceB))))
  refine ⟨max d₁ ⌈exp L⌉₊,h₁.trans (le_max_left _ _),?_⟩
  intro d hd
  obtain ⟨hd₁,hd₂⟩ := max_le_iff.mp hd
  have hd' : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hl : L ≤ log (d:ℝ) := (le_log_iff_exp_le (zero_lt_one.trans hd')).mpr
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr hd₂))
  have hmin := (le_max_left _ _).trans hl
  obtain ⟨hb,hbig⟩ := max_le_iff.mp ((le_log_iff_exp_le (log_pos hd')).mpr
    ((le_max_right _ _).trans hl))
  obtain ⟨_,_,_,_,N,D,_⟩ := choose100 hmin hb
  refine ⟨hbig,N,D,?_⟩
  intro V _ hm hn
  have hℓ : 1 ≤ log (d:ℝ) := by linarith only [hmin]
  have hs : (d:ℝ)^6 ≤ Fintype.card V :=
    (le_mul_of_one_le_right (by positivity) hℓ).trans hn
  have H : ScopeH50.Data (Fintype.card V) d (log d) :=
    ⟨hmin,exp_log (zero_lt_one.trans hd'),(pow_le_pow_right₀ hd'.le (by decide : 2 ≤ 6)).trans hs⟩
  have hfail := add_le_add (hbase d hd₁ V hm hn) (probability100 H hn hm hb D)
  refine le_trans (prob_le (Q:=fun G => ¬ready99 d G ∨ exception100 d N G) ?_)
    (le_trans (UnionH50.two d ?_) (hfail.trans ?_))
  · intro G _ hf
    by_cases h : ready99 d G
    · right
      by_contra hex
      apply hf
      refine ⟨h,fun q hq => ambient100 h.1.2.2.2.2 ?_⟩
      exact fun j hj he => hex ⟨(q,j),(mem100 H).mpr ⟨hq,hj⟩,he⟩
    exact Or.inl h
  · exact fun _ h => h
  · rw [← add_div]
    apply div_le_div_of_nonneg_right _ H.hn.le
    linarith only [one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ hd'.le (n:=5)) (one_le_pow₀ hℓ (n:=2))]

end PaperB.Redraw93
#print axioms PaperB.Redraw93.event100
