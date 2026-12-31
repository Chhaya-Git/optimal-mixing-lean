module
public import Collect113

@[expose] public section

/-! Simultaneous covering for all tilted source tables, including large
entries. Neither alignment nor a bound on the Hellinger distance is
needed at this step. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {ℓ r : ℝ} {a : Cell q}

theorem Profile.large113 {Q : Cell q → (Fin (d+2) → Cell q) → ℝ}
    (D : Profile x Q) (H : Scale (d+2) q ℓ r) (ha : 0 < cell x a)
    (hne : largeCells (tilted x Q a) ≠ ∅) :
    LightBound112 (d+1) a (tilted x Q a) := by
  let t := tilted x Q a
  have ht : Law t := tilt_law (freq_law (D.law a ha) D.len) (D.positive_ref ha)
  intro u hu
  have hi := retained_good112 a.1 (lineRow t)
  have hj := retained_good112 a.2 (lineCol t)
  have hI := retained_sub112 a.1 (lineRow t)
  have hJ := retained_sub112 a.2 (lineCol t)
  have hc := Set.Ioo_subset_Icc_self hu
  exact H.collect113 ht hi hj hne (H.baseline113 ht a (tilt_compat111 x Q a)) hc
    (D.cover_path_pos111 ha hI hJ hc)

theorem Profile.path113 (D : Profile x P) (H : Scale d q ℓ r) (ha : 0 < cell x a) :
    PathInput111 d a (tilted x P a) := by
  by_cases he : largeCells (tilted x P a) = ∅
  · exact D.small_path112 ha H he
  have hd : 2 ≤ d := by
    have h : (2:ℝ) ≤ d := by linarith only [H.dp,H.many]
    exact_mod_cast h
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hd
  exact D.light_path112 ha H (D.large113 H ha he)

theorem Scale.covers113 (H : Scale d q ℓ r) : Covers d q :=
  covers111 fun D _ _ ha _ => D.path113 H ha

theorem Profile.gain113 (D : Profile x P) (H : Scale d q ℓ r) (ha : 0 < cell x a) :
    let t := tilted x P a
    ∃ S : Finset (Cell q), (∀ b ∈ S, GoodCell t (tol q) b) ∧
      gain x P a ≤ (1+tol q)*(∑ b ∈ S, keepExp d t b) + price111 a t := by
  intro t
  obtain ⟨S,F,G,e,hg,he,hb,hc,hd,hr⟩ := D.path113 H ha
  refine ⟨S,hg,?_⟩
  have ht := H.tol_bounds.1
  have hi := integrate111 S (base111 d t) (slope111 d t) (by positivity) hc hd hr
  have hs (b : Cell q) :
      exp (base111 d t b + slope111 d t b) = keepExp d t b := by
    unfold base111 slope111 keepExp
    congr 1
    ring
  simp_rw [hs] at hi
  have heq : F 1 = gain x P a := he
  rw [←heq]
  change F 0 + e ≤ price111 a t at hb
  linarith only [hi,hb]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Profile.large113
#print axioms PaperB.Overlap107.Profile.path113
#print axioms PaperB.Overlap107.Scale.covers113
#print axioms PaperB.Overlap107.Profile.gain113
