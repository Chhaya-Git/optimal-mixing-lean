module
public import Sandwich118

@[expose] public section

/-! For a fixed sufficiently small positive balance tolerance the balanced pairing means are approximated by unrestricted central factorial sums. The error is negligible on every fixed polynomial scale after normalization. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {d q : ℕ}

def balancedOne118 (d q : ℕ) (ε : ℝ) : Set (OneData114 d q) :=
  {Z | ∀ i, |Z.1 i - 1/(q:ℝ)| < ε}

def balancedTwo118 (d q : ℕ) (ε : ℝ) : Set (Data114 d q) :=
  {Z | (∀ i, |(∑ j, Z.1 i j) - 1/(q:ℝ)| < ε) ∧
    (∀ j, |(∑ i, Z.1 i j) - 1/(q:ℝ)| < ε)}

private theorem single_in118 {V : Type} [Fintype V] {U : Set (OneData114 d q)}
    {f : V → Fin q × (Fin d → Fin q)} (hv : ∀ v, validOne114 (f v).1 (f v).2)
    (h : singleData115 f ∈ U) : f ∈ singleSet115 V d q U :=
  mem_filter.mpr ⟨mem_univ _,hv,h⟩

private theorem pair_in118 {V : Type} [Fintype V] {U : Set (Data114 d q)}
    {f : V → Cell q × (Fin d → Cell q)} (hv : ∀ v, valid (f v).1 (f v).2)
    (h : pairedData115 f ∈ U) : f ∈ pairedSet115 V d q U :=
  mem_filter.mpr ⟨mem_univ _,hv,h⟩

theorem reduce118 (hq : 3 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
    ∀ (k : ℕ) (η : ℝ), 0 < η → ∃ n₀ : ℕ,
      ∀ (V J : Type) [Fintype V] [Nonempty V] [Fintype J]
        (e : J × Bool ≃ V × Fin d), n₀ ≤ Fintype.card V →
      let n := Fintype.card V
      (n:ℝ)^k * exp (-(n:ℝ)*Draw84.rate d q) *
        |pairMean115 e (singleSet115 V d q (balancedOne118 d q ε)) -
          central118 J oneN117 (singleSet115 V d q (oneBall117 d q (window117 n)))| < η ∧
      (n:ℝ)^k * exp (-(n:ℝ)*(2*Draw84.rate d q)) *
        |pairMean115 e (pairedSet115 V d q (balancedTwo118 d q ε)) -
          central118 J twoN117 (pairedSet115 V d q (twoBall117 d q (window117 n)))| < η := by
  obtain ⟨δ,hδ,ht⟩ := tails117 hq hl hb hs
  have hd : 0 < d := by have := spare114 hq hl hb; omega
  refine ⟨δ,hδ,?_⟩
  intro ε he hεδ k η hη
  obtain ⟨n₁,h₁⟩ := inside118 hq hd he
  obtain ⟨n₂,h₂⟩ := ht k η hη
  refine ⟨max n₁ n₂,?_⟩
  intro V J _ _ _ e hV
  obtain ⟨ha,hb'⟩ := h₁ V ((max_le_iff.mp hV).1)
  obtain ⟨hc,hd'⟩ := h₂ V J e ((max_le_iff.mp hV).2)
  dsimp only
  rw [←single_central118 e hd,←paired_central118 e hd]
  constructor
  · have h := diff118 e (singleSet115 V d q (oneBall117 d q (window117 (Fintype.card V))))
      (singleSet115 V d q (balancedOne118 d q ε))
      (singleSet115 V d q (oneBall117 d q (window117 (Fintype.card V)))ᶜ)
      (fun f hf => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hf).2.1,ha f hf⟩)
      (fun _ hf hn => single_in118 (mem_filter.mp hf).2.1
        (fun ho => hn (single_in118 (mem_filter.mp hf).2.1 ho)))
    rw [abs_of_nonneg h.1]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h.2 (by positivity)) hc
  have h := diff118 e (pairedSet115 V d q (twoBall117 d q (window117 (Fintype.card V))))
    (pairedSet115 V d q (balancedTwo118 d q ε))
    (pairedSet115 V d q {Z | Z ∉ twoBall117 d q (window117 (Fintype.card V)) ∧ near114 Z.1 δ})
    (fun f hf => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hf).2.1,hb' f hf⟩)
    (by
      intro f hf hn
      obtain ⟨_,hv,hf'⟩ := mem_filter.mp hf
      exact pair_in118 hv ⟨(fun ho => hn (pair_in118 hv ho)),
        (fun i => (hf'.1 i).le.trans hεδ),(fun i => (hf'.2 i).le.trans hεδ)⟩)
  rw [abs_of_nonneg h.1]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h.2 (by positivity)) hd'

end PaperB.Overlap107
#print axioms PaperB.Overlap107.reduce118
