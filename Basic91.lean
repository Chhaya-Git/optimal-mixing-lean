module
public import Setup91
public import Logs91
public import Absorb91

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Penalty87
open Finset Real PaperB.Draw84
variable {V α : Type*} [Fintype V] [Fintype α] [DecidableEq α] [Nonempty V]
    {d M Q m : ℕ} {ℓ C₀ B z : ℝ}

omit [Nonempty V] [DecidableEq α] in
theorem CountSetup.active_real (a : CountSetup V α d M Q m ℓ C₀ B z) :
    1 < (Fintype.card α : ℝ)-1 ∧ (Fintype.card α : ℝ)-1 ≤ (Q:ℝ)+1 := by
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast a.active
  have h2 : (m:ℝ) ≤ Q := by exact_mod_cast a.shrink
  rw [a.palette,Nat.cast_add,Nat.cast_ofNat]
  constructor <;> linarith

theorem CountSetup.vertex_price (a : CountSetup V α d M Q m ℓ C₀ B z)
    (c : V → α) (blank : α) (F : Finset V)
    (adm : Admissible Q m ℓ C₀ B z c blank F) :
    let n := (Fintype.card V : ℝ)
    let b := ((exterior c blank).card : ℝ)
    let pp := (Fintype.card α : ℝ)-1
    let k := testedSize c blank F B z
    (n-b)*log pp + M*log (1-(1-fractionOf (exterior c blank))^2/pp) + k*log (p d Q) ≤
      -(4/5)*n/((Q:ℝ)+1) + (n-k)*ℓ := by
  intro n b pp k
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have ht := sub_nonneg.mpr (fraction_le_one (exterior c blank))
  have hu : 1-fractionOf (exterior c blank) ≤ 1 :=
    sub_le_self _ (by unfold fractionOf; positivity)
  have hb : b = n*(1-(1-fractionOf (exterior c blank))) := by
    rw [sub_sub_cancel]
    exact (mul_div_cancel₀ b hn.ne').symm
  have hB := a.nonnegB
  have hz := a.nonnegZ
  have hk : k ≤ n-b := by
    unfold k testedSize firstSize
    exact le_trans (sub_le_self _ (by positivity))
      ((sub_le_self _ hz).trans (sub_le_self _ (Nat.cast_nonneg _)))
  have hM : (M:ℝ) = n*d/2 := by
    have he : n*d = 2*(M:ℝ) := by unfold n; exact_mod_cast a.edges
    linarith
  rw [hM]
  apply (retain_rate a.active_real.1 a.active_real.2 ht hu hn.le hb hk
    (Nat.cast_nonneg d) (by simpa using a.upper) a.logq (log (p d Q))).trans
  apply add_le_add_left
  have hr := a.rate
  simp only [Draw84.rate,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel] at hr
  have hk' : 4/5*n ≤ k := adm.enough
  have hk0 : 0 ≤ k := le_trans (by positivity) hk'
  apply (mul_le_mul_of_nonneg_left hr hk0).trans
  apply (mul_le_mul_of_nonpos_right hk' (by
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))).trans
  exact le_of_eq (by ring)

end PaperB.Penalty87
#print axioms PaperB.Penalty87.CountSetup.vertex_price
