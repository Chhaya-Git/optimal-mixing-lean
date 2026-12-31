module
public import MomentsBH50

@[expose] public section

/-! A uniform pairing admits a proper balanced colouring with subexponential lower probability. -/
noncomputable section
open scoped Classical
open Finset Real HistBE50 ProjectBE50 ModeBE50 SlotsBF50
open FirstBF50 JointBG50 OverlapBG50 CancelBG50
namespace PairedBH50
set_option maxHeartbeats 1900000
variable {V X Y I J : Type*} [Fintype V] [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {g : V → I} {f : I → ℕ} {n d m s t k : ℕ} {ℓ z a b c : ℝ}

open ControlBH50 MomentsBH50

def cost (I : Type*) [Fintype I] (n m : ℕ) := 2*one n m I + two n m I

lemma nonneg (P : Deals V d m → Prop) : 0 ≤ prob P := by unfold prob; positivity

theorem lower (H : Data (Fintype.card V) d (Fintype.card I) m s t ℓ) :
    exp (-cost I (Fintype.card V) m) ≤
      prob (V:=V) (d:=d) (m:=m) (works I) := by
  have ht := (pow_le_pow_left₀ (mul_nonneg (exp_pos _).le
    (show 0 ≤ scale (Fintype.card V) (Fintype.card I) m by
      unfold scale
      have := FirstBF50.pos H.min
      positivity)) (first H) 2).trans (cauchy V I s d m)
  have hh := ht.trans (mul_le_mul_of_nonneg_left (second H) (nonneg _))
  have hp : 0 < scale (Fintype.card V) (Fintype.card I) m := by
    have hk : 0 < Fintype.card I := by have := H.min; omega
    have hr := FirstBF50.pos H.min
    unfold scale
    positivity
  rw [mul_pow,← mul_assoc] at hh
  have he := le_of_mul_le_mul_right hh (pow_pos hp 2)
  rw [cost,neg_add,exp_add,exp_neg (two _ _ _),← div_eq_mul_inv,div_le_iff₀ (exp_pos _),
    show -(2*one (Fintype.card V) m I) = (↑(2:ℕ):ℝ)* -one (Fintype.card V) m I by norm_num,
    exp_nat_mul]
  exact he

universe u
theorem estimate (I : Type u) [Fintype I] (n m r : ℕ) (hn : n ≤ r) (hm : 2*m ≤ r) :
    cost I n m ≤ 6*(Fintype.card I:ℝ)^2*(1+log (2*r+1)) := by
  let k := Fintype.card I
  have hk : k ≤ k*k := Nat.le_mul_self _
  have h₁ (X : Type u) [Fintype X] (a : ℕ) (ha : a ≤ r) (hx : Fintype.card X ≤ k*k) :
      price X a ≤ (k:ℝ)^2*(1+log (2*r+1)) := by
    have hp : 0 ≤ log (2*(a:ℝ)+1) := log_nonneg (by simp)
    unfold price
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · rw [pow_two];exact_mod_cast hx
    exact add_le_add_right (log_le_log (by positivity) (by gcongr)) _
  have h₂ : Fintype.card (OffBF50.Labels I) ≤ k*k := by
    rw [OffBF50.labels]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have h₃ : Fintype.card (I × I) ≤ k*k := le_of_eq (Fintype.card_prod _ _)
  unfold cost one two budget
  change _ ≤ 6*(k:ℝ)^2*(1+log (2*r+1))
  linarith only [h₁ I n hn hk,h₁ _ m (by omega) h₂,h₁ _ n hn h₃,h₁ _ _ hm h₃]

end PairedBH50
#print axioms PairedBH50.lower
#print axioms PairedBH50.estimate
