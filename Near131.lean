module
public import Error131
public import Rescale131
public import Stability131
public import Bounds131

@[expose] public section

/-! On a fixed open neighbourhood, the cost of every compatible system is approximated uniformly in its decoration. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter
variable {K : Type} [Fintype K] {d q : ℕ}

def value131 (ρ : Equiv.Perm K) (d q : ℕ) :=
  polynomial131 ρ (oneFlat114 q,oneWord114 d) / ((d:ℝ)/mOne117 q)^(Fintype.card K)

theorem near131 (hq : 3 ≤ q) (hd : q-1 ≤ d) (ρ : Equiv.Perm K)
    {η : ℝ} (hη : 0 < η) :
    ∃ U : Set (OneData114 d q), IsOpen U ∧ (oneFlat114 q,oneWord114 d) ∈ U ∧
      ∀ᶠ n in evenSizes115 d, ∀ (h : Even (n*d)) (ε : ℝ), 0 < moment118 (deal125 h) q ε 1 → ∀
        (f : Fin n → marked118 (Fin q) d), (∀ v, validOne114 (f v).1 (f v).2) →
        singleData115 f ∈ U →
        |term131 h ε ρ f - value131 ρ d q * weight131 h ε f| ≤ η * weight131 h ε f := by
  let c := (d:ℝ) / mOne117 q
  let B := polynomial131 ρ (oneFlat114 q,oneWord114 d)
  have hc : 0 < c := by
    have h₁ : (1:ℝ) < q := by exact_mod_cast (show 1 < q by omega)
    have h₂ : 0 < d := by omega
    unfold c mOne117
    exact div_pos (by positivity) (mul_pos (by positivity) (sub_pos.mpr h₁))
  obtain ⟨δ,hδ,hc',hstab⟩ := stability131 (B := B) (Fintype.card K) hc hη
  obtain ⟨U,hU,href,hport⟩ := port131 hq hd δ hδ
  let S := {Z : OneData114 d q | |polynomial131 ρ Z - B| < δ}
  have hS : IsOpen S := isOpen_lt ((polynomial_cont131 ρ).sub continuous_const).abs continuous_const
  refine ⟨U ∩ S,hU.inter hS,⟨href,by simpa [S,B] using hδ⟩,?_⟩
  have hk := (tendsto_natCast_atTop_atTop.const_mul_atTop hδ).eventually
    (eventually_ge_atTop (2*(Fintype.card K:ℝ)))
  have he := (error_limit131 d (Fintype.card K)).eventually (gt_mem_nhds hδ)
  apply Eventually.filter_mono (evenSizes115.le d)
  filter_upwards [hk,he,eventually_ge_atTop 1] with n hkn hen hn
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  intro h ε hm f hf hu
  let D := (Fintype.card (space125 d n):ℝ) * moment118 (deal125 h) q ε 1
  have hD : 0 ≤ D := mul_nonneg (Nat.cast_nonneg _) hm.le
  have hr := rescale131 h ρ f hf hn hc' hD hkn (hport f hf hu.1)
  refine hstab _ _ _ (weight_nn131 h ε f) ?_ hr.1 hr.2
  have hs : |polynomial131 ρ (singleData115 f) - B| < δ := hu.2
  have hb := (error_bound131 hn ρ f).trans hen.le
  rw [abs_le] at hb ⊢
  rw [abs_lt] at hs
  constructor <;> linarith only [hb,hs]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.near131
