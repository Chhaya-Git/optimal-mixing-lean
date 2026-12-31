module
public import Fixed90
public import UnionH50

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Penalty87
open Finset Real
variable {V α : Type*} [Fintype V] [DecidableEq α]

omit [Fintype V] in
/-- Remove the sites whose contribution to the truncated sum is ℓ.
At most W sites are removed and the remaining total is at most Wℓ. -/
theorem trim_sites (A : Finset V) (U : V → ℝ) (hU : ∀ x, 0 ≤ U x)
    {ℓ W : ℝ} (hl : 0 < ℓ) (ht : (∑ x ∈ A, min (U x) ℓ) ≤ W*ℓ) :
    ∃ Y ⊆ A, (A.card : ℝ) ≤ Y.card + W ∧ (∑ x ∈ Y, U x) ≤ W*ℓ := by
  let Y := A.filter fun x => U x < ℓ
  let T := A.filter fun x => ¬ U x < ℓ
  have hs : (∑ x ∈ Y, U x) + (T.card : ℝ)*ℓ ≤ W*ℓ := by
    apply le_trans _ ht
    rw [← sum_filter_add_sum_filter_not A (fun x => U x < ℓ)]
    refine le_of_eq (congrArg₂ (· + ·) ?_ ?_)
    · exact sum_congr rfl fun x hx => (min_eq_left (mem_filter.mp hx).2.le).symm
    · rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun x hx => (min_eq_right (le_of_not_gt (mem_filter.mp hx).2)).symm
  refine ⟨Y,filter_subset _ _,?_,?_⟩
  · have hw : (T.card : ℝ) ≤ W := by
      apply le_of_mul_le_mul_right _ hl
      exact (le_add_of_nonneg_left (sum_nonneg fun x _ => hU x)).trans hs
    have he : (Y.card : ℝ)+T.card = A.card := by
      exact_mod_cast card_filter_add_card_filter_not (s:=A) (fun x => U x < ℓ)
    linarith only [he,hw]
  · exact (le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ T.card*ℓ)).trans hs

def candidateSets (c : V → α) (blank : α) (K : ℝ) :=
  univ.filter fun Y : Finset V => (∀ x ∈ Y, c x ≠ blank) ∧ K ≤ Y.card

def truncatedEvent [Fintype α] (d : ℕ) (c : V → α) (blank : α)
    (F : Finset V) (K W ℓ : ℝ) (G : Network V) : Prop :=
  Centred45.residual G d ∧
  (∀ x, c x ≠ blank → ∀ y ∈ G.nb x, c y ≠ c x) ∧
  ∃ A : Finset V, (∀ x ∈ A, c x ≠ blank) ∧ K ≤ A.card ∧
    (∀ x ∈ A, ∀ i ∈ required c blank x, 0 < neighbourCount G c x i) ∧
    (∑ x ∈ A, min (released G c F (required c blank) x : ℝ) ℓ) ≤ W*ℓ

theorem trim_event [Fintype α] (d : ℕ) (c : V → α) (blank : α)
    (F : Finset V) {K W ℓ : ℝ} (hl : 0 < ℓ) (G : Network V)
    (he : truncatedEvent d c blank F K W ℓ G) :
    ∃ Y ∈ candidateSets c blank (K-W), profileEvent d c blank F Y (W*ℓ) G := by
  obtain ⟨spec,proper,A,ha,hk,hcov,ht⟩ := he
  obtain ⟨Y,hy,hw,hu⟩ := trim_sites A (fun x => (released G c F (required c blank) x : ℝ))
    (fun _ => Nat.cast_nonneg _) hl ht
  exact ⟨Y,mem_filter.mpr ⟨mem_univ _,fun x hx => ha x (hy hx),by linarith only [hk,hw]⟩,
    spec,proper,fun x hx => hcov x (hy hx),hu⟩

end PaperB.Penalty87
#print axioms PaperB.Penalty87.trim_sites
#print axioms PaperB.Penalty87.trim_event
