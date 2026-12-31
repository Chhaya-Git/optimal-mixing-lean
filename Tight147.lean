module
public import Main141
public import Main146

@[expose] public section

/-! A single tight error term for the logarithms of all positive-side counts at a fixed degree. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter Results110 EnsembleY50
variable {d q n a b : ℕ} {A δ γ : ℝ}

def outlier147 (d q : ℕ) (B : ℝ) (G : Network (Fin n)) :=
  Y115 q G = 0 ∨ B ≤ |log (Y115 q G) - (n:ℝ)*Draw84.rate d q|

theorem tight_set147 (hl : 10^36 ≤ log (d:ℝ)) (S : Finset ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in evenSizes115 d,
      uniform d (fun G : Network (Fin n) =>
        ∃ q ∈ S, positive137 d q ∧ outlier147 d q B G) < ε := by
  induction S using Finset.induction_on with
  | empty =>
    intro ε hε
    exact ⟨1,one_pos,Eventually.of_forall fun _ => by simp [uniform,hε]⟩
  | @insert q S _ ih =>
    intro ε hε
    obtain ⟨C,hC,hs⟩ := ih _ (half_pos hε)
    by_cases hq : positive137 d q
    · obtain ⟨K,hK,hk⟩ := log_count135 hq.1 hl hq.2.1 hq.2.2 _ (half_pos hε)
      refine ⟨max C K,hC.trans_le (le_max_left _ _),?_⟩
      filter_upwards [hs,hk] with n hn hn'
      refine lt_of_le_of_lt (UnionH50.two
        (A:=fun G : Network (Fin n) => ∃ r ∈ S, positive137 d r ∧ outlier147 d r C G)
        (B:=outlier147 (n:=n) d q K) d ?_) ((add_lt_add hn hn').trans_eq (add_halves ε))
      rintro G ⟨r,hr,hr',ho⟩
      rcases mem_insert.mp hr with h|h
      · subst r
        exact Or.inr (ho.imp_right (fun z => (le_max_right _ _).trans z))
      exact Or.inl ⟨r,h,hr',ho.imp_right (fun z => (le_max_left _ _).trans z)⟩
    refine ⟨C,hC,?_⟩
    filter_upwards [hs] with n hn
    refine lt_of_le_of_lt (umono135 d ?_) (hn.trans (half_lt_self hε))
    rintro G ⟨r,hr,hp,ho⟩
    exact ⟨r,(mem_insert.mp hr).resolve_left (fun h => hq (h ▸ hp)),hp,ho⟩

theorem tight147 (hl : 10^36 ≤ log (d:ℝ)) (hδ : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in evenSizes115 d,
      uniform d (fun G : Network (Fin n) =>
        ∃ q, positive137 d q ∧ outlier147 d q B G) < δ := by
  obtain ⟨B,hB,h⟩ := tight_set147 hl (range (d+1)) δ hδ
  refine ⟨B,hB,?_⟩
  filter_upwards [h] with n hn
  refine lt_of_le_of_lt (umono135 d ?_) hn
  rintro G ⟨r,hr,ho⟩
  exact ⟨r,mem_range.mpr (Nat.lt_succ_of_le (band135 hr.1 hl hr.2.1).2),hr,ho⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.tight_set147
#print axioms PaperB.Overlap107.tight147
