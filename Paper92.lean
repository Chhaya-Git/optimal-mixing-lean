module
public import Choices92
public import Paper91

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Tables92
open Real Finset Penalty87
variable {V : Type*} [Fintype V]

private theorem load_budget {t d n q j k f u : ℝ} (hd : 0 ≤ d) (hn : 0 < n)
    (hq : 0 < q) (hj : 0 ≤ j) (hk : 0 < k) (hkq : k ≤ q)
    (hf : 0 < f) (ht : 1/2 ≤ t) (ht' : t ≤ 1-j/k) (hu : f ≤ u/(t*n)) :
    t*n*(d/n) ≤ (q-j)*(d/q) ∧ 2*(d*f/4) ≤ u*(d/n) := by
  have htq : t ≤ 1-j/q := ht'.trans (sub_le_sub_left (div_le_div_of_nonneg_left hj hk hkq) 1)
  have ht0 : 0 < t := by linarith
  have hu' := (le_div_iff₀ (by positivity : 0 < t*n)).mp hu
  constructor
  · rw [← mul_div_assoc, mul_right_comm t n d,mul_div_cancel_right₀ _ hn.ne']
    refine (mul_le_mul_of_nonneg_right htq hd).trans_eq ?_
    field_simp
  · have h₁ : f*n/2 ≤ u := by
      apply le_trans _ hu'
      nlinarith only [mul_le_mul_of_nonneg_left ht (mul_pos hf hn).le]
    rw [← mul_div_assoc u d n, le_div_iff₀ hn]
    nlinarith only [mul_le_mul_of_nonneg_right h₁ hd]

/-- Section 7(b), strengthened to arbitrary partial assignments and any subset
of the coloured vertices. An exterior vertex can also be used as a centre. -/
def countB (q : ℕ) (ℓ C₀ K f : ℝ) (G : Network V) : Prop :=
  ∀ j : ℕ, j < deletionLimit q →
    ∀ (c : V → Option (Fin (q-j))) (F : Finset V),
    (∀ x ∈ F, c x ≠ none) →
    let t := 1 - fractionOf (exterior c none)
    1-C₀/ℓ ≤ t → t ≤ 1-(j:ℝ)/deletionLimit q →
    f ≤ (F.card:ℝ)/(t*Fintype.card V) →
    (Fintype.card V:ℝ)/1000 ≤
      (univ.filter fun x => (missing G c none x:ℝ) ≤ ℓ).card →
    ((univ.filter fun x =>
      (released G c F (required c none) x:ℝ) < threshold K f ℓ).card:ℝ)
      ≤ (Fintype.card V:ℝ)/10000

theorem to_countB [Nonempty V] {d q : ℕ} {ℓ C₀ K f : ℝ} (hq : 2 ≤ q)
    (hf : 0 < f) (hc : C₀/ℓ ≤ 1/2) (G : Network V)
    (h : ∀ j ∈ range (deletionLimit q), manyChoices d ((d:ℝ)/q) ℓ K f
      (none : Option (Fin (q-j))) G) : countB q ℓ C₀ K f G := by
  intro j hj c F inside t ht ht' hF hY
  have h₁ : j < q := by unfold deletionLimit at hj; omega
  have hn : (0:ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hk : (0:ℝ) < deletionLimit q := Nat.cast_pos.mpr (by omega)
  have hkq : (deletionLimit q:ℝ) ≤ q := Nat.cast_le.mpr (by unfold deletionLimit; omega)
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr (by omega)
  obtain ⟨hb,hu⟩ := load_budget (Nat.cast_nonneg d) hn hq' (Nat.cast_nonneg j) hk hkq
    hf (by linarith only [ht,hc] : 1/2 ≤ t) ht' hF
  have he : eligible d ((d:ℝ)/q) f c none F := by
    have hcard : ((univ.erase (none : Option (Fin (q-j)))).card:ℝ) = (q:ℝ)-j := by
      rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_option,
        Fintype.card_fin,Nat.add_sub_cancel,Nat.cast_sub h₁.le]
    have heq : t*Fintype.card V = (Fintype.card V:ℝ)-(exterior c none).card := by
      unfold t fractionOf
      rw [sub_mul,one_mul,div_mul_cancel₀ _ hn.ne']
    rw [eligible, sum_mass _ _ _ _ inside, sum_full_mass,hcard,← heq]
    exact ⟨hb,hu⟩
  refine le_of_lt (h j (mem_range.mpr hj) c F he
    (univ.filter fun x => (missing G c none x:ℝ) ≤ ℓ) (by linarith only [hn,hY])
      (fun _ hx => (mem_filter.mp hx).2) _ ?_)
  intro x hx
  exact le_of_lt (mem_filter.mp hx).2

end PaperB.Tables92
#print axioms PaperB.Tables92.to_countB
