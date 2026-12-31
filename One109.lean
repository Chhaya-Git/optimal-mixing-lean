module
public import SourceMass108
public import EqualSmall108
public import Main108

@[expose] public section

/-! A one-column lower bound on retained sources suffices for an
averaged estimate, with the two-column correction fully included. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {ℓ r : ℝ}

def tinyTail (d : ℕ) := exp (-((d:ℝ)^(1/4:ℝ)))

def OneHit (d : ℕ) (t : Cell q → ℝ) (i : Fin q) (r : ℝ) : Prop :=
  ∀ j ≠ i, 999/1000*exp (-r)*coupon d t j - tinyTail d ≤
      chance (d:=d) (rowsWithout i {j}) t / Draw84.p d (q-1)

def ColRegular (t : Cell q → ℝ) (i : Fin q) (r : ℝ) : Prop :=
  ∃ ε : ℝ, ε ≤ 1 ∧ r*ε ≤ 1 ∧ ∀ j ≠ i, |(q:ℝ)*lineCol t j - 1| ≤ ε

def Coupon (x : Fin q → Fin q → ℝ) (P : Cell q → (Fin d → Cell q) → ℝ) (a : Cell q) :=
  couponSum d (tilted x P a) a.1

theorem Profile.retained_log (D : Profile x P) (H : Scale d q ℓ r) (hx : MassBound x)
    (a : Cell q) (ha : 0 < cell x a) (hs : a ∈ sources108 x P)
    (hm : ColRegular (tilted x P a) a.1 r) (h1 : OneHit d (tilted x P a) a.1 r) :
    log (pairHit x P a / Draw84.p d (q-1)) ≤
      -(998/1000)*exp (-r)*Coupon x P a + (q:ℝ)*tinyTail d := by
  obtain ⟨he,_,_,hh⟩ := (mem_sources108 a).mp hs
  have hq : 8 ≤ q := by exact_mod_cast (show (8:ℝ) ≤ q by linarith only [H.many])
  have hp := H.qp
  obtain ⟨ht,ht',_⟩ := H.source_bounds
  have hh' := hh.trans (div_le_div_of_nonneg_right (pow_le_one₀ ht.le ht' (n:=2)) hp.le)
  have hw := D.coupon_small H hx ha hh' a.1
  have hv : Law (tilted x P a) := tilt_law (freq_law (D.law a ha) D.len) (D.positive_ref ha)
  have ha' : (a.1,a.1) = a := Prod.ext rfl he
  obtain ⟨ε,hε,hr,hcol⟩ := hm
  have hpos : 0 < chance (d:=d) (valid (a.1,a.1)) (tilted x P a) := by
    rw [ha']; exact D.hit_pos a ha
  have h := bound_from_single hv hq H.low H.eqn hε hr hcol hpos h1
  rw [ha'] at h
  have ht₀ : 0 ≤ tinyTail d := (exp_pos _).le
  have h₀ := mul_nonneg (exp_pos (-r)).le (couponSum_nonneg hv d a.1)
  change log (chance (d:=d) (valid a) (tilted x P a) / _) ≤ _
  unfold Coupon
  linarith only [h,mul_le_mul_of_nonneg_right hw h₀,ht₀]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Profile.retained_log

