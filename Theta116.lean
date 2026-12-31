module
public import Cost112

@[expose] public section

/-! The one-step repeat parameter in the cycle calculation. Here Q is
the number of names available at a source, so q = Q+1. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Draw84
set_option maxHeartbeats 1200000
variable {d Q q : ℕ}

def theta116 (d Q : ℕ) : ℝ := (p (d-1) Q / p d Q - 1) / ((Q:ℝ)-1)

theorem last_draw116 (hQ : 2 ≤ Q) (hd : 1 ≤ d) :
    p d Q - p (d-1) Q = (1-1/(Q:ℝ))^(d-1)*p (d-1) (Q-1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Q ≠ 0)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hk : 0 < (k:ℝ) := Nat.cast_pos.mpr (by omega)
  have hu : 1/((k:ℝ)+1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have he : 1/((k:ℝ)+1)/(1-1/((k:ℝ)+1)) = 1/k := by
    have hx := sub_pos.mpr hu
    have h : 1-1/((k:ℝ)+1) = (k:ℝ)/(k+1) := by field_simp; ring
    rw [h,div_div_div_cancel_right₀ (by positivity : (k:ℝ)+1 ≠ 0)]
  rw [p_succ_cover,Nat.succ_sub_one,Nat.succ_sub_one,p,p,Nat.cast_succ,
    cover_sub_succ hu.ne,he]

theorem theta_exact116 (hQ : 2 ≤ Q) (hd : Q ≤ d) :
    -theta116 d Q =
      (1-1/(Q:ℝ))^(d-1) / ((Q:ℝ)-1) * (p (d-1) (Q-1) / p d Q) := by
  have hp := p_pos (by omega : 0 < Q) hd
  have hq : (2:ℝ) ≤ Q := by exact_mod_cast hQ
  have hx : 0 < (Q:ℝ)-1 := by linarith
  rw [theta116,show p (d-1) Q = p d Q - (1-1/(Q:ℝ))^(d-1)*p (d-1) (Q-1)
    by linarith only [last_draw116 hQ (by omega : 1 ≤ d)]]
  field_simp
  ring

theorem theta_ratio116 (hQ : 2 ≤ Q) (hd : Q ≤ d)
    (ht : (d:ℝ)*(1-1/(Q:ℝ))^(d-1)/Q ≤ 1/20) :
    p (d-1) (Q-1) / p d Q ∈
      Set.Icc (1:ℝ) (1+10*((d:ℝ)*(1-1/(Q:ℝ))^(d-1)/Q)) := by
  obtain ⟨hp,hl,hu,_⟩ := finite_ratio hQ hd (by omega : Q-1 < Q) ht
  rw [Nat.sub_add_cancel (by omega : 1 ≤ Q)] at hp hl hu
  rw [Set.mem_Icc,p,p,Nat.cast_sub (by omega : 1 ≤ Q),Nat.cast_one]
  exact ⟨(one_le_div hp).mpr hl,(div_le_iff₀ hp).mpr hu⟩

theorem theta_neg116 (hQ : 2 ≤ Q) (hd : Q ≤ d) : theta116 d Q < 0 := by
  apply neg_pos.mp
  rw [theta_exact116 hQ hd]
  have hq : (2:ℝ) ≤ Q := by exact_mod_cast hQ
  have hx : 0 < (Q:ℝ)-1 := by linarith
  have hb : 0 < 1-1/(Q:ℝ) :=
    sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ) < Q)).mpr (by linarith))
  have hp := p_pos (by omega : 0 < Q) hd
  have hp' := p_pos (by omega : 0 < Q-1) (by omega : Q-1 ≤ d-1)
  positivity

end PaperB.Overlap107
#print axioms PaperB.Overlap107.last_draw116
#print axioms PaperB.Overlap107.theta_exact116
#print axioms PaperB.Overlap107.theta_ratio116
#print axioms PaperB.Overlap107.theta_neg116
