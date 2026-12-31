module
public import Retain54

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Rare44 Redraw48 Moves49 Rates49 Lift52
open SparseS50 SourceB50 SelectS50 Incoming50 BulkB50 JointB50
namespace Background54
set_option maxHeartbeats 1500000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
    {b u P R T ℓ : ℝ} {x : V} {i : C} {s t : LState G L}


def active (b T ℓ : ℝ) (t : LState G L) (i : C) (x : V) :=
  x ∈ domain t i ∧ 1/(T*ℓ) ≤ actRate b x t

def enough (b T ℓ : ℝ) (t : LState G L) (i : C) :=
  (Fintype.card V:ℝ)/512 ≤ mass (active b T ℓ t i)

lemma modest_active (hb : 0 < b) (ht : b ≤ T*ℓ) (hk : kernel i b s t ≠ 0)
    (h : modest T ℓ s x) (h₀ : t.1.val x ≠ i)
    (h₁ : ∀ y ∈ G.nb x, t.1.val y ≠ i) : active b T ℓ t i x := by
  refine ⟨(member ..).mpr ⟨h₀,mem_filter.mpr ⟨?_,?_⟩⟩,?_⟩
  · rw [h.2.1]
    exact mem_univ _
  · exact fun y hy => Ne.symm (h₁ y hy)
  apply one_div_le_one_div_of_le (hb.trans_le (le_max_left _ _))
  refine max_le ht ?_
  have he : ((act L t x).card:ℝ) ≤ ((act L s x).card:ℝ)+1 := by exact_mod_cast growth hk
  exact le_trans (sub_le_iff_le_add.mpr he) h.2.2

lemma pointwise (hb : 0 < b) (ht : b ≤ T*ℓ) (hk : kernel i b s t ≠ 0) (x : V) :
    ind (modest T ℓ s x) ≤ ind (active b T ℓ t i x) + ind (t.1.val x = i) +
      ∑ y ∈ G.nb x, ind (t.1.val y = i) := by
  have hn : 0 ≤ ∑ y ∈ G.nb x, ind (t.1.val y = i) := sum_nonneg fun _ _ => ind_nonneg _
  have ha := ind_nonneg (active b T ℓ t i x)
  have hj := ind_nonneg (t.1.val x = i)
  by_cases h : modest T ℓ s x
  · rw [ind_pos h]
    by_cases a : t.1.val x = i
    · rw [ind_pos a]
      linarith
    by_cases c : ∀ y ∈ G.nb x, t.1.val y ≠ i
    · rw [ind_pos (modest_active hb ht hk h a c)]
      linarith
    push Not at c
    obtain ⟨y,hy,he⟩ := c
    have h' := single_le_sum (f:=fun y => ind (t.1.val y = i)) (fun _ _ => ind_nonneg _) hy
    rw [ind_pos he] at h'
    linarith
  rw [ind_neg h]
  positivity

end Background54
