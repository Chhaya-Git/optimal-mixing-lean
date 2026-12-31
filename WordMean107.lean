module
public import Gibbs107

@[expose] public section

/-! The law of a letter at a uniform position in a random word. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1000000

variable {A : Type*} [Fintype A] {d : ℕ} {π : (Fin d → A) → ℝ} {a : A}

def freq (π : (Fin d → A) → ℝ) (a : A) : ℝ :=
  (∑ z, ∑ i, if z i = a then π z else 0) / (d:ℝ)

theorem freq_average (hd : 0 < d) (f : A → ℝ) :
    (∑ z, π z * ∑ i, f (z i)) = d * ∑ a, freq π a * f a := by
  have hd' : (d:ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  rw [mul_sum]
  simp only [freq,←mul_assoc,mul_div_cancel₀ _ hd',sum_mul]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun a z =>
    ∑ i : Fin d, (if z i = a then π z else 0) * f a)]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_sum,sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp [ite_mul]

theorem freq_law (hp : Law π) (hd : 0 < d) : Law (freq π) := by
  refine ⟨fun a => div_nonneg (sum_nonneg fun z _ => sum_nonneg fun _ _ => ?_)
    (Nat.cast_nonneg _),?_⟩
  · split
    · exact hp.nn z
    · exact le_rfl
  have h := freq_average (π:=π) hd (fun _ => 1)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    ←sum_mul,hp.total,one_mul] at h
  apply mul_left_cancel₀ (show (d:ℝ) ≠ 0 from (Nat.cast_pos.mpr hd).ne')
  rw [mul_one]
  exact h.symm

theorem freq_support (hp : Law π) (hd : 0 < d) (z : Fin d → A) (hz : 0 < π z)
    (i : Fin d) : 0 < freq π (z i) := by
  refine div_pos (sum_pos' (fun t _ => sum_nonneg fun j _ => ?_) ⟨z,mem_univ _,?_⟩)
    (Nat.cast_pos.mpr hd)
  · split
    · exact hp.nn t
    · exact le_rfl
  refine sum_pos' (fun j _ => ?_) ⟨i,mem_univ _,?_⟩
  · split
    · exact hz.le
    · exact le_rfl
  simpa using hz

theorem freq_witness (ha : 0 < freq π a) : ∃ z, 0 < π z ∧ ∃ i, z i = a := by
  by_contra! hn
  apply (not_le.mpr ha)
  refine div_nonpos_of_nonpos_of_nonneg (sum_nonpos fun z _ => sum_nonpos fun i _ => ?_)
    (Nat.cast_nonneg _)
  split
  · rename_i hi
    exact le_of_not_gt fun hz => hn z hz i hi
  · exact le_rfl

end PaperB.Overlap107
#print axioms PaperB.Overlap107.freq_average
#print axioms PaperB.Overlap107.freq_law
#print axioms PaperB.Overlap107.freq_support
#print axioms PaperB.Overlap107.freq_witness
