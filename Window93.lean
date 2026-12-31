module
public import Params93
public import Density93
public import Main92

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Tables92
open Real Finset EnsembleY50

/-- No rate assumption is needed for the second estimate. -/
def inBand (d q : ℕ) : Prop :=
  2 ≤ q ∧ |(d:ℝ)/q - (log d-2*log (log d)+log 2)| ≤ 1/10

variable {d q : ℕ} {C₀ B : ℝ}

theorem band_size (hd : 1 < d) (hl : 100 ≤ log (log d)) (hb : inBand d q) :
    q ∈ Icc 1 d := by
  have hp := log_pos (by exact_mod_cast hd : (1:ℝ) < d)
  obtain ⟨hq,hw⟩ := hb
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr (by omega)
  have h := (le_div_iff₀ hq').mp (band93 hl hp hw).1
  rw [one_mul] at h
  exact mem_Icc.mpr ⟨by omega, Nat.cast_le.mp h⟩

theorem scale_of_band (hd : 1 < d) (hB : 1 < B)
    (hl : 10^10*(1+2*B) ≤ log (log d)) (hb : inBand d q) :
    Scale d ((d:ℝ)/q) (log d) (margin B) (fraction B) := by
  have hd' : (1:ℝ) < d := by exact_mod_cast hd
  have hp := log_pos hd'
  obtain ⟨_,hw⟩ := hb
  obtain ⟨hr,hr'⟩ := band93 (by linarith only [hl,hB]) hp hw
  obtain ⟨hf,hk,hk',hbig,hm,hprice⟩ := parameters hB hp hl
  refine ⟨hk',hk,by linarith only [hr],hr',hf,hbig,?_,?_,hprice⟩
  · have ht := density93 (r:=(d:ℝ)/q) hp (by linarith only [(abs_le.mp hw).2])
    rwa [exp_log (by linarith only [hd'])] at ht
  · have ht := room93 hp hr' hk' hf hm
    rwa [exp_log (by linarith only [hd'])] at ht

theorem explicit_b {V : Type*} [Fintype V]
    (hh : Even (Fintype.card V*d)) (hd : 1 < d)
    (hn : (d:ℝ)^6*log d ≤ Fintype.card V)
    (hB : 1 < B) (hl : 10^10*(1+2*B) ≤ log (log d))
    (hc : 4*C₀ ≤ log (log d)) (hb : inBand d q) :
    uniform d (fun G : Network V =>
      ¬countB q (log d) C₀ (margin B) (fraction B) G) ≤
      q*exp (-(Fintype.card V:ℝ)*log d) := by
  have hd' : (1:ℝ) < d := by exact_mod_cast hd
  have hp := log_pos hd'
  have hs : 100 ≤ log (log d) := by linarith only [hl,hB]
  have he := log_le_sub_one_of_pos hp
  have hq := (mem_Icc.mp (band_size hd hs hb)).2
  have h₁ : 16 ≤ d := by
    have hlg := log_le_sub_one_of_pos (by linarith only [hd'] : (0:ℝ) < d)
    exact_mod_cast (show 16 ≤ (d:ℝ) by linarith only [hs,he,hlg])
  have h₂ : (d:ℝ)^3 ≤ Fintype.card V := by
    apply le_trans (pow_le_pow_right₀ hd'.le (by decide : 3 ≤ 6))
    apply le_trans _ hn
    exact le_mul_of_one_le_right (by positivity) (by linarith only [hs,he])
  have h₃ : C₀/log d ≤ 1/2 := (div_le_iff₀ hp).mpr (by linarith only [he,hc,hp])
  exact lemma_count_b h₁ h₂ hh hb.1 hq h₃ (scale_of_band hd hB hl hb)

end PaperB.Tables92
#print axioms PaperB.Tables92.band_size
#print axioms PaperB.Tables92.scale_of_band
#print axioms PaperB.Tables92.explicit_b
