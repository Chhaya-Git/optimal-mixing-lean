module
public import PadBJ50

@[expose] public section

/-! A uniform lower tail estimate after adding the leftover vertices. -/
noncomputable section
open scoped Classical
open Finset Real SlotsBF50 CellBI50
namespace ExtendBJ50
set_option maxHeartbeats 1900000
variable {V X Y I J : Type*} [Fintype V] [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {g : V → I} {f : I → ℕ} {n d m s t k : ℕ} {ℓ z a b c : ℝ}

open DefectBJ50
variable {m₀ m₁ r : ℕ}

lemma factorial (a b : ℕ) : (a+b).factorial ≤ a.factorial*(a+b)^b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc,Nat.factorial_succ,pow_succ,← mul_assoc]
    conv => lhs;rw [mul_comm]
    exact Nat.mul_le_mul_right _ (ih.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))

lemma extend (I : Type*) [Fintype I] [Nonempty I]
    (hn : n+r = Fintype.card V) (hd : Fintype.card V*d = 2*m)
    (h₀ : n*d = 2*m₀) (h₁ : r*d = 2*m₁) (hm : 0 < m)
    (hp : exp (-a) ≤ prob (V:=Fin n) (d:=d) (m:=m₀) (MomentsBH50.works I)) :
    exp (-(a+(r:ℝ)*d*log (2*m))) ≤
      prob (fun e : Deals V d m => (defects I e:ℝ) ≤ m₁) := by
  have hs : m₀+m₁=m := by
    rw [← hn,add_mul,h₀,h₁] at hd
    omega
  let W := Fintype.equivOfCardEq (show Fintype.card (Fin n ⊕ Fin r) = Fintype.card V by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,hn])
  let M := Fintype.equivOfCardEq (show Fintype.card (Fin m₀ ⊕ Fin m₁) = Fintype.card (Fin m) by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,hs])
  let U := Fintype.equivOfCardEq (size (show Fintype.card (Fin r)*d = 2*m₁ by simpa using h₁))
  have he := Nat.cast_le (α:=ℝ) |>.mpr (PadBJ50.enlarge W M I U)
  have hz : 0 < ((2*m).factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hz' : 0 < ((2*m₀).factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have ht : ((2*m).factorial:ℝ) ≤ (2*m₀).factorial*exp ((r:ℝ)*d*log (2*m)) := by
    rw [← Nat.cast_mul,exp_nat_mul,exp_log (by positivity),h₁]
    have hh := factorial (2*m₀) (2*m₁)
    rw [← mul_add,hs] at hh
    exact_mod_cast hh
  rw [prob,count (show Fintype.card (Fin n)*d = 2*m₀ by simpa using h₀),le_div_iff₀ hz'] at hp
  rw [prob,count hd,le_div_iff₀ hz]
  refine (mul_le_mul_of_nonneg_left ht (exp_pos _).le).trans ?_
  refine le_trans ?_ (le_trans hp ?_)
  rw [mul_left_comm,← exp_add,show -(a+(r:ℝ)*d*log (2*m))+r*d*log (2*m) = -a by ring,mul_comm]
  refine le_trans ?_ he
  apply le_of_eq
  congr 2
  ext e
  simp

end ExtendBJ50
#print axioms ExtendBJ50.extend
