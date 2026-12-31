module
public import SecantVerified

@[expose] public section

/-! A fractional choice of sites may be replaced by the same integer
    budget of sites after the test function has been fixed. -/

noncomputable section
open Real Finset
open scoped Classical
namespace Flags.Secant.Adaptive

variable {V : Type*}

/-- Take the largest m nonnegative scores. The proof subtracts a
    minimal score and recurses on a smaller ambient set. -/
theorem top (s : Finset V) (m : ℕ) (w a : V → ℝ)
    (hw : ∀ x ∈ s, 0 ≤ w x ∧ w x ≤ 1) (ha : ∀ x ∈ s, 0 ≤ a x)
    (ht : ∑ x ∈ s, w x ≤ m) (hm : m ≤ s.card) :
    ∃ t ⊆ s, t.card = m ∧ ∑ x ∈ s, w x * a x ≤ ∑ x ∈ t, a x := by
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    by_cases he : s.card = m
    · refine ⟨s, Finset.Subset.refl s, he, Finset.sum_le_sum fun x hx => ?_⟩
      exact mul_le_of_le_one_left (ha x hx) (hw x hx).2
    have hs : s.Nonempty := card_pos.mp (by omega)
    obtain ⟨y,hy,hmin⟩ := s.exists_min_image a hs
    have hs' := erase_subset y s
    have hc : m ≤ (s.erase y).card := by rw [card_erase_of_mem hy]; omega
    have ht' : ∑ x ∈ s.erase y, w x ≤ m :=
      le_trans (sum_le_sum_of_subset_of_nonneg hs' (fun x hx _ => (hw x hx).1)) ht
    obtain ⟨t,hsub,htm,hval⟩ := ih (s.erase y) (erase_ssubset hy) (fun x => a x - a y)
      (fun x hx => hw x (hs' hx)) (fun x hx => sub_nonneg.mpr (hmin x (hs' hx))) ht' hc
    refine ⟨t, hsub.trans hs', htm, ?_⟩
    have heq : ∑ x ∈ s.erase y, w x * (a x - a y) = ∑ x ∈ s, w x * (a x - a y) := by
      simpa using sum_erase_add _ (fun x => w x * (a x - a y)) hy
    change ∑ x ∈ s.erase y, w x * (a x - a y) ≤ ∑ x ∈ t, (a x - a y) at hval
    rw [heq, sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, htm] at hval
    simp only [mul_sub, sum_sub_distrib, ← sum_mul] at hval
    linarith only [hval, mul_le_mul_of_nonneg_right ht (ha y hy)]

#print axioms top

theorem select (s : Finset V) (m : ℕ) (w a : V → ℝ)
    (hw : ∀ x ∈ s, 0 ≤ w x ∧ w x ≤ 1) (ha : ∀ x ∈ s, 0 ≤ a x)
    (ht : ∑ x ∈ s, w x ≤ m) :
    ∃ t ⊆ s, t.card ≤ m ∧ ∑ x ∈ s, w x * a x ≤ ∑ x ∈ t, a x := by
  by_cases hm : m ≤ s.card
  · obtain ⟨t,ht,hm,hv⟩ := top s m w a hw ha ht hm
    exact ⟨t,ht,hm.le,hv⟩
  · exact ⟨s,Finset.Subset.refl s,by omega, Finset.sum_le_sum fun x hx =>
      mul_le_of_le_one_left (ha x hx) (hw x hx).2⟩

open Chain

variable {Ω T : Type*} [Fintype Ω] {p : Ω → ℝ} {X : V → Update Ω T}
    {U : Finset V} {m : ℕ} {N : V → Finset V}

def weighted (p : Ω → ℝ) (X : V → Update Ω T) (U : Finset V)
    (w : V → V → ℝ) (f : Ω → ℝ) :=
  ∑ x ∈ U, ∑ y ∈ U, w x y * pair p ((X x).site p f) ((X y).site p f)

def feasible (N : V → Finset V) (U : Finset V) (m : ℕ) (w : V → V → ℝ) : Prop :=
  ∀ x, (∀ y ∈ U \ N x, 0 ≤ w x y ∧ w x y ≤ 1) ∧
    (∀ y ∈ U ∩ N x, w x y = 1) ∧
    ((N x).card:ℝ) + ∑ y ∈ U \ N x, w x y ≤ m

lemma rounded {w : V → V → ℝ} (hp : ∀ i, 0 < p i) (ha : localComm p X N)
    (hw : feasible N U m w) (f : Ω → ℝ) :
    ∃ N' : V → Finset V, (∀ x, (N' x).card ≤ m) ∧ localComm p X N' ∧
      weighted p X U w f ≤ nearby p X U N' f := by
  let a := fun x y => pair p ((X x).site p f) ((X y).site p f)
  have hx (x) : ∃ t ⊆ U \ N x, (N x).card + t.card ≤ m ∧
      ∑ y ∈ U \ N x, w x y * a x y ≤ ∑ y ∈ t, a x y := by
    obtain ⟨h1,_,h3⟩ := hw x
    have hn : (N x).card ≤ m := by
      exact_mod_cast (le_trans (le_add_of_nonneg_right
        (Finset.sum_nonneg fun y hy => (h1 y hy).1)) h3)
    have ht : ∑ y ∈ U \ N x, w x y ≤ ((m - (N x).card : ℕ):ℝ) := by
      rw [Nat.cast_sub hn]; linarith
    have hpos (y) (hy : y ∈ U \ N x) : 0 ≤ a x y := by
      unfold a
      rw [← far_pair p X N ha x y (Finset.mem_sdiff.mp hy).2 f, ← Update.Q_mass]
      exact mass_nn p hp _
    obtain ⟨t,hs,hc,hv⟩ := select _ _ _ _ h1 hpos ht
    exact ⟨t,hs,by omega,hv⟩
  choose t ht hc hv using hx
  refine ⟨fun x => N x ∪ t x,fun x => le_trans (card_union_le _ _) (hc x),?_,?_⟩
  · exact fun x y h => ha x y fun k => h (Finset.mem_union_left _ k)
  refine Finset.sum_le_sum fun x hx => ?_
  change ∑ y ∈ U, w x y * a x y ≤ ∑ y ∈ U ∩ (N x ∪ t x), a x y
  have e₁ : U \ (U ∩ N x) = U \ N x := by ext; simp
  have e₂ : U ∩ (N x ∪ t x) = t x ∪ U ∩ N x := by
    ext y
    have hsub := fun (h : y ∈ t x) => Finset.mem_sdiff.mp (ht x h)
    simp only [mem_inter, mem_union]
    tauto
  have hd : Disjoint (t x) (U ∩ N x) := by
    exact disjoint_left.mpr fun y hy hz =>
      (mem_sdiff.mp (ht x hy)).2 (mem_inter.mp hz).2
  rw [← sum_sdiff (show U ∩ N x ⊆ U from inter_subset_left),
    e₁, e₂, sum_union hd]
  apply add_le_add (hv x)
  exact le_of_eq (sum_congr rfl fun y hy => by rw [(hw x).2.1 y hy, one_mul])

#print axioms rounded
end Flags.Secant.Adaptive
