module
public import Accuracy142
public import Power142
public import Witness142

@[expose] public section

/-! A necessary time for two-sided relative pointwise accuracy, with no dependence on maximum degree. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Flags Flags.Secant Results110
variable {V : Type} [Fintype V] {G : Network V} {q k : ℕ} {η : ℝ}

theorem necessary142 (hn : 1 < Fintype.card V) (hq : 2 ≤ q)
    (he : Nonempty (G.State (Fin q))) (hη : 0 < η) (h : accuracy G q η k) :
    (1-1/(Fintype.card V:ℝ))^k ≤ η := by
  have hn' : 1 < (Fintype.card V:ℝ) := by exact_mod_cast hn
  have hρ : 0 < 1-1/(Fintype.card V:ℝ) :=
    sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr (by simpa using hn'))
  have hn₀ : 0 < Fintype.card V := by omega
  obtain ⟨f,hf,hp,hr⟩ := witness142 (G:=G) hn₀ hq he
  exact le_of_mul_le_mul_right
    ((power142 hn₀ f hp hρ hr k).trans (accuracy142 hη h f hf)) hp

theorem logarithm142 {n : ℝ} (hn : 1 < n)
    (h : (1-1/n)^k ≤ η) : (n-1)*log (1/η) ≤ k := by
  have hn' : 0 < n-1 := sub_pos.mpr hn
  have hρ : 0 < 1-1/n := sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr (by simpa using hn))
  have hu := log_le_sub_one_of_pos (inv_pos.mpr hρ)
  rw [log_inv,show (1-1/n)⁻¹ = 1+1/(n-1) by
    rw [show 1-1/n = (n-1)/n by field_simp]
    rw [inv_div]
    field_simp
    ring] at hu
  have hb := log_le_log (pow_pos hρ k) h
  rw [log_pow] at hb
  rw [one_div,log_inv,mul_comm,← le_div_iff₀ hn']
  exact le_trans (show -log η ≤ (k:ℝ)*(-log (1-1/n)) by linarith only [hb])
    ((mul_le_mul_of_nonneg_left (show -log (1-1/n) ≤ 1/(n-1) by linarith only [hu])
      (Nat.cast_nonneg k)).trans_eq (by ring))

theorem time_lower142 (hn : 1 < Fintype.card V) (hq : 2 ≤ q)
    (he : Nonempty (G.State (Fin q))) (hη : 0 < η) (h : accuracy G q η k) :
    ((Fintype.card V:ℝ)-1)*log (1/η) ≤ k :=
  logarithm142 (by exact_mod_cast hn) (necessary142 hn hq he hη h)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.necessary142
#print axioms PaperB.Overlap107.logarithm142
#print axioms PaperB.Overlap107.time_lower142
