module
public import Main134
public import Explicit110
public import Huge91

@[expose] public section

/-! Relate the isolation result to the same legal moves, rate and
palette convention used for the heat-bath theorem. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset Results110
set_option maxHeartbeats 1700000

theorem band135 {d q : ℕ} (hq : 2 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : |(d:ℝ)/q - (log d - 2*log (log d) + log 2)| ≤ 1/10) :
    3 ≤ q ∧ q ≤ d := by
  have hd : 0 < (d:ℝ) := by
    by_contra! h
    rw [le_antisymm h (Nat.cast_nonneg _),log_zero] at hl
    norm_num at hl
  have hbig := Penalty87.huge_linear (Real.exp_log hd) (by linarith only [hl])
  have hp : 0 < log (d:ℝ) := by linarith only [hl]
  have h := log_le_sub_one_of_pos (show 0 < log (d:ℝ)/4 by positivity)
  rw [log_div hp.ne' (by norm_num)] at h
  constructor
  · by_contra! hq'
    have he : q = 2 := by omega
    subst q
    rw [Nat.cast_ofNat] at hb
    have hll := log_nonneg (show 1 ≤ log (d:ℝ) by linarith only [hl])
    linarith only [hl,hbig,hll,(abs_le.mp hb).2,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have h1 : 1 ≤ (d:ℝ)/q := by
    linarith only [hl,h,(abs_le.mp hb).1,log_nonneg (by norm_num : (1:ℝ) ≤ 2),
      log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  have hq' : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  exact_mod_cast (one_le_div hq').mp h1

theorem rate135 {d q : ℕ} (hq : 2 ≤ q) :
    Draw84.rate d q = log (q:ℝ) + (d:ℝ)/2*log (1-1/(q:ℝ)) + log (coverFraction d q) := by
  have he : Draw84.p d (q-1) = coverFraction d q :=
    Draw84.p_eq_surjective_fraction d (q-1) (by omega)
  rw [Draw84.rate,he]

variable {V : Type} [Fintype V]

theorem count135 (q : ℕ) (G : Network V) :
    Y115 q G = ((univ.filter fun s : G.State (Fin q) =>
      ∀ t, Relation.ReflTransGen (G.move univ) s t → t = s).card:ℝ) := by
  let S := univ.filter fun s : G.State (Fin q) =>
    ∀ t, Relation.ReflTransGen (G.move univ) s t → t = s
  have he : (univ.filter fun c : V → Fin q => frozen115 G c) =
      S.image (fun s => s.val) := by
    ext c
    constructor
    · intro hc
      have h := (mem_filter.mp hc).2
      exact mem_image.mpr ⟨⟨c,h.proper⟩,
        mem_filter.mpr ⟨mem_univ _,(frozen_reach115 G _).mp h⟩,rfl⟩
    rintro hc
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hc
    exact mem_filter.mpr ⟨mem_univ _,(frozen_reach115 G s).mpr (mem_filter.mp hs).2⟩
  rw [Y115,he,card_image_of_injective _ Subtype.val_injective]

theorem movecount135 (q : ℕ) (G : Network V) :
    Y115 q G = ((univ.filter fun s : G.State (Fin q) =>
      ∀ t, G.move univ s t → t = s).card:ℝ) := by
  rw [count135]
  apply congrArg Nat.cast
  apply congrArg Finset.card
  ext s
  simp only [mem_filter,←frozen_move115 G s,←frozen_reach115 G s]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.band135
#print axioms PaperB.Overlap107.rate135
#print axioms PaperB.Overlap107.count135
#print axioms PaperB.Overlap107.movecount135
