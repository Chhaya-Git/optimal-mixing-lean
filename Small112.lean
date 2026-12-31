module
public import Origin112

@[expose] public section

/-! The entire no-large-entry case of the local covering bound.
There is no conditional coverage hypothesis in these results. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {ℓ r : ℝ} {a : Cell q}

theorem Profile.small_two112 {Q : Cell q → (Fin (d+2) → Cell q) → ℝ}
    (D : Profile x Q) (ha : 0 < cell x a) (H : Scale (d+2) q ℓ r)
    (he : largeCells (tilted x Q a) = ∅) :
    PathInput111 (d+2) a (tilted x Q a) := by
  let t := tilted x Q a
  have ht : Law t := tilt_law (freq_law (D.law a ha) D.len) (D.positive_ref ha)
  have hi := retained_good112 a.1 (lineRow t)
  have hj := retained_good112 a.2 (lineCol t)
  refine D.small_source111 ha H he (I:=retained112 a.1 (lineRow t))
    (J:=retained112 a.2 (lineCol t)) ?_
  refine ⟨H.ratios112 (lineRow_law ht) a.1,H.ratios112 (col_law111 ht) a.2,
    hi,hj,H.compare112 ht hi hj,H.start112 ht ?_⟩
  exact D.cover_path_pos111 ha (retained_sub112 _ _) (retained_sub112 _ _)
    (Set.left_mem_Icc.mpr zero_le_one)

theorem Profile.small_path112 (D : Profile x P) (ha : 0 < cell x a) (H : Scale d q ℓ r)
    (he : largeCells (tilted x P a) = ∅) :
    PathInput111 d a (tilted x P a) := by
  have hd : 2 ≤ d := by
    have h : (2:ℝ) ≤ d := by linarith only [H.dp,H.many]
    exact_mod_cast h
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hd
  exact D.small_two112 ha H he

theorem Profile.small_gain112 (D : Profile x P) (ha : 0 < cell x a) (H : Scale d q ℓ r)
    (he : largeCells (tilted x P a) = ∅) :
    gain x P a ≤ tol q * Mzero a (tilted x P a) + √q * deltaSq (tilted x P a) := by
  let t := tilted x P a
  obtain ⟨S,F,G,e,hg,hf,hb,hc,hd,hr⟩ := D.small_path112 ha H he
  have hs : S = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro b h
    have hm : b ∈ largeCells (tilted x P a) := mem_filter.mpr ⟨mem_univ _,(hg b h).heavy⟩
    rw [he] at hm
    exact notMem_empty _ hm
  have ht := H.tol_bounds.1
  have hi := integrate111 S (base111 d t) (slope111 d t) (by positivity) hc hd hr
  rw [hs,sum_empty,mul_zero,add_zero] at hi
  rw [he,card_empty,Nat.cast_zero,mul_zero,zero_add] at hb
  have hh : F 1 = gain x P a := hf
  exact hh ▸ hi.trans hb

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Profile.small_path112
#print axioms PaperB.Overlap107.Profile.small_gain112
