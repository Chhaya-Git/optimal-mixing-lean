module
public import Light112

@[expose] public section

/-! Signed remainder for a nonproduct source with at least one large
entry. The rate statement below is conditional on this one bound. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {ℓ r : ℝ} {a : Cell q} {t : Cell q → ℝ}

def LightBound112 (d : ℕ) (a : Cell q) (t : Cell q → ℝ) : Prop :=
  let I := retained112 a.1 (lineRow t)
  let J := retained112 a.2 (lineCol t)
  ∀ u ∈ Set.Ioo (0:ℝ) 1, (∑ b ∈ (heavy112 I J t)ᶜ, term112 d I J t u b) ≤
    tol q/q * ((largeCells t).card:ℝ) + tol q/2 * Mzero a t + √q * deltaSq t

theorem Profile.light_path112 {Q : Cell q → (Fin (d+1) → Cell q) → ℝ}
    (D : Profile x Q) (ha : 0 < cell x a) (H : Scale (d+1) q ℓ r)
    (hl : LightBound112 d a (tilted x Q a)) :
    PathInput111 (d+1) a (tilted x Q a) := by
  let t := tilted x Q a
  let I := retained112 a.1 (lineRow t)
  let J := retained112 a.2 (lineCol t)
  have ht : Law t := tilt_law (freq_law (D.law a ha) D.len) (D.positive_ref ha)
  have hi := retained_good112 a.1 (lineRow t)
  have hj := retained_good112 a.2 (lineCol t)
  have hI := retained_sub112 a.1 (lineRow t)
  have hJ := retained_sub112 a.2 (lineCol t)
  have hp (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
      0 < covChance111 (mix111 t u) (d+1) I J := D.cover_path_pos111 ha hI hJ hu
  apply D.of_subset111 ha
  refine ⟨I,J,hI,hJ,heavy112 I J t,heavy_good112 hi hj,?_⟩
  intro u hu
  have hc := Set.Ioo_subset_Icc_self hu
  have h₁ := H.heavy_price112 ht hi hj hc (hp u hc)
  have h₂ := H.start112 (a:=a) ht (hp 0 (Set.left_mem_Icc.mpr zero_le_one))
  rw [split_slope112 ht]
  unfold price111
  dsimp only [I,J,t] at *
  linarith only [h₁,h₂,hl u hu]

def Remainder112 (d q : ℕ) : Prop :=
  ∀ {x : Fin q → Fin q → ℝ} {P : Cell q → (Fin d → Cell q) → ℝ},
    Profile x P → Aligned x → ∀ a, 0 < cell x a → hsrc x P a < 1/√q →
    tilted x P a ≠ product111 (tilted x P a) → largeCells (tilted x P a) ≠ ∅ →
    LightBound112 (d-1) a (tilted x P a)

theorem Scale.covers112 (H : Scale d q ℓ r) (h : Remainder112 d q) : Covers d q := by
  have hd : 0 < d := Nat.cast_pos.mp (show (0:ℝ) < d by linarith only [H.dp,H.qp])
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  apply covers111
  intro x P D hx a ha hh
  by_cases ht : tilted x P a = product111 (tilted x P a)
  · exact D.of_derivative111 ha (product_budget111 D ha ht)
  by_cases he : largeCells (tilted x P a) = ∅
  · exact D.small_path112 ha H he
  exact D.light_path112 ha H (h D hx a ha hh ht he)

theorem Profile.rate112 (D : Profile x P) (hl : 10^36 ≤ log (d:ℝ))
    (hb : |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q) (h : Remainder112 d q) :
    phi x P ≤ 2*Draw84.rate d q ∧ (phi x P = 2*Draw84.rate d q → Independent x P) :=
  D.rate109 hl hb hs ((scale_of_band D.bal.large hl rfl rfl hb).covers112 h)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Profile.light_path112
#print axioms PaperB.Overlap107.Scale.covers112
#print axioms PaperB.Overlap107.Profile.rate112
