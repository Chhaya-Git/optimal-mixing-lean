module
public import Product114

@[expose] public section

/-! Evaluation of the independent functional. For a uniform distribution,
the entropy is the logarithm of its support size. The edge entropy then
splits into the entropy of the source and that of a compatible letter. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ} {P : Cell q → (Fin d → Cell q) → ℝ}

theorem Law.uniform_entropy114 {A : Type*} [Fintype A] {p : A → ℝ}
    (hp : Law p) {M : ℝ} (hu : ∀ a, 0 < p a → p a = 1/M) :
    entropy p = log M := by
  have he (a : A) : p a * log (p a) = p a * (-log M) := by
    rcases (hp.nn a).eq_or_lt with ha|ha
    · rw [←ha,zero_mul,zero_mul]
    rw [hu a ha,one_div,log_inv]
  simp only [entropy,he,←sum_mul,hp.total,one_mul,neg_neg]

theorem Independent.phi114 (hi : Independent x P) (D : Profile x P) :
    phi x P = 2 * Draw84.rate d q := by
  have hq := D.bal.large
  have hq' : 0 < (q:ℝ) := by linarith only [size D.bal]
  have hQ : 0 < (q:ℝ)-1 := by linarith only [size D.bal]
  have hx (a : Cell q) : cell x a = 1/(q:ℝ)^2 := hi.1 _ _
  have hl (a : Cell q) : Law (P a) := D.law a (by rw [hx]; positivity)
  have he := (cell_law D.bal).uniform_entropy114 (M:=(q:ℝ)^2) (fun a _ => hx a)
  have hf (a : Cell q) : entropy (freq (P a)) = log (((q:ℝ)-1)^2) := by
    apply (freq_law (hl a) D.len).uniform_entropy114
    intro b hb
    rw [hi.2.1] at hb ⊢
    by_cases h : compat a b
    · exact ite_eq_left h
    rw [ite_eq_right h] at hb
    exact (lt_irrefl _ hb).elim
  have hw (a : Cell q) : entropy (P a) = log ((((q:ℝ)-1)^d * Draw84.p d (q-1))^2) := by
    rw [←card_pair114 hq a d]
    apply (hl a).uniform_entropy114
    intro z hz
    rw [hi.2.2] at hz ⊢
    by_cases h : valid a z
    · exact ite_eq_left h
    rw [ite_eq_right h] at hz
    exact (lt_irrefl _ hz).elim
  have hdiv : 1 - 1/(q:ℝ) = ((q:ℝ)-1)/q := by field_simp
  rw [phi,D.chain,he]
  simp only [hw,hf,←sum_mul,(cell_law D.bal).total,one_mul]
  rw [Draw84.rate,hdiv,log_div hQ.ne' hq'.ne']
  simp only [log_pow,log_mul (pow_pos hQ d).ne' D.p_pos.ne',Nat.cast_ofNat]
  ring

theorem product_phi114 (hq : 3 ≤ q) (hd : q - 1 ≤ d) :
    phi (flat114 q) (productWord114 d) = 2 * Draw84.rate d q :=
  (product_independent114 hq hd).phi114 (product_profile114 hq hd)

theorem product_feasible114 (hq : 3 ≤ q) (hd : q - 1 ≤ d) :
    Profile (flat114 q) (productWord114 d) ∧
      Independent (flat114 q) (productWord114 d) ∧
      phi (flat114 q) (productWord114 d) = 2 * Draw84.rate d q :=
  ⟨product_profile114 hq hd,product_independent114 hq hd,product_phi114 hq hd⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Law.uniform_entropy114
#print axioms PaperB.Overlap107.Independent.phi114
#print axioms PaperB.Overlap107.product_phi114
#print axioms PaperB.Overlap107.product_feasible114
