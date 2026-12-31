module
public import Union91

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Penalty87
open Finset Real EnsembleY50

/-- f is the fraction of the coloured vertices which may move.
The two small exceptional sets have a common total budget z in the
coverage-only argument. -/
theorem room_for_flags {n b g z B f : ℝ}
    (hn : 0 < n) (hb : 0 ≤ b) (hu : 20*b ≤ n) (hz : 20*z ≤ n)
    (hB : 0 ≤ B) (hf : 0 ≤ f) (hg : g = f*(n-b))
    (hsmall : f ≤ 1/(20*(1+2*B))) :
    4/5*n ≤ n-b-g-z-2*B*g ∧ B*f*n ≤ 2*B*g := by
  have hf' := (le_div_iff₀ (by positivity : 0 < 20*(1+2*B))).mp hsmall
  have hgn : g ≤ f*n := by rw [hg]; exact mul_le_mul_of_nonneg_left (sub_le_self _ hb) hf
  have hu' : f*n ≤ 2*g := by
    rw [hg]
    linarith only [mul_le_mul_of_nonneg_left hu hf,mul_nonneg hf hn.le]
  have hcap := mul_le_mul_of_nonneg_right hf' hn.le
  constructor
  · linarith only [hcap,hu,hz,hn,mul_le_mul_of_nonneg_left hgn
      (show 0 ≤ 1+2*B by positivity)]
  · linarith only [mul_le_mul_of_nonneg_left hu' hB]

variable {V α : Type*} [Fintype V] [Fintype α] [DecidableEq α] [Nonempty V]
    {d M Q m : ℕ} {ℓ C₀ B z : ℝ}

def releaseCount (G : Network V) (c : V → α) (blank : α) (F Z : Finset V) (ℓ : ℝ) :=
  ∑ x ∈ blockedSites c blank F Z, min (released G c F (required c blank) x : ℝ) ℓ

/-- A single conclusion for every partial colouring and every allowed
change of the move rules on Z, on the complement of the counted event. -/
theorem CountSetup.conclusion (a : CountSetup V α d M Q m ℓ C₀ B z)
    (hc : 20*C₀ ≤ ℓ) (hz : 20*z ≤ Fintype.card V)
    (G : Network V) (spec : Centred45.residual G d)
    (c : V → α) (blank : α) (F Z : Finset V)
    (good : ¬counted d Q m ℓ C₀ B z blank G)
    (proper : ∀ x, c x ≠ blank → ∀ y ∈ G.nb x, c y ≠ c x)
    (moves : ∀ x ∉ Z, x ∈ F ↔ movable G c blank Z x)
    (inside : ∀ x ∈ F, c x ≠ blank)
    (outside : fractionOf (exterior c blank) ≤ C₀/ℓ)
    (deficit : (Q:ℝ)-m ≤ (((3*(Q+1)+3)/4 : ℕ):ℝ)*fractionOf (exterior c blank))
    (budget : (Z.card:ℝ) + Fintype.card V / (((Q:ℝ)+1)*ℓ^2) ≤ z)
    (f : ℝ) (fg : (F.card:ℝ) = f*((Fintype.card V:ℝ)-(exterior c blank).card)) :
    1/(((Q:ℝ)+1)*ℓ^2) ≤ f ∧
    (f ≤ 1/(20*(1+2*B)) → B*f*ℓ*Fintype.card V < releaseCount G c blank F Z ℓ) := by
  let n := (Fintype.card V:ℝ)
  let b := ((exterior c blank).card:ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hl := a.pos
  have hu : 20*b ≤ n := by
    have h₁ : C₀/ℓ ≤ 1/20 := by rw [div_le_div_iff₀ hl (by norm_num : (0:ℝ) < 20)]; linarith
    have h₂ : b/n ≤ 1/20 := outside.trans h₁
    linarith only [(div_le_iff₀ hn).mp h₂]
  have hpos : 0 < n-b := by linarith
  have hf : 0 ≤ f := nonneg_of_mul_nonneg_left
    (fg ▸ Nat.cast_nonneg F.card : 0 ≤ f*(n-b)) hpos
  have hz' : (Z.card:ℝ) ≤ z :=
    le_trans (le_add_of_nonneg_right (by positivity)) budget
  have hn' : 4/5*n ≤ n-b-z := by linarith only [hu,hz,hn]
  have contra := counted_of_moves G c blank F Z spec proper moves inside a.nonnegB hl.le
    outside deficit hz' hn'

  constructor
  · by_contra! h
    apply good (contra (Or.inl ?_))
    apply le_trans _ budget
    apply add_le_add le_rfl
    rw [fg]
    have hb : 0 ≤ b := Nat.cast_nonneg _
    apply (mul_le_mul h.le (sub_le_self _ hb) hpos.le (by positivity)).trans
    exact le_of_eq (by ring)
  · intro h
    obtain ⟨hr,hw⟩ := room_for_flags hn (show 0 ≤ b from Nat.cast_nonneg _) hu hz
      a.nonnegB hf fg h
    by_contra! hs
    apply good (contra (Or.inr ⟨hr,?_⟩))
    apply hs.trans
    unfold n at hw
    linarith only [mul_le_mul_of_nonneg_right hw hl.le]

end PaperB.Penalty87
#print axioms PaperB.Penalty87.CountSetup.conclusion
