module
public import SplitBJ50

@[expose] public section

/-! An explicit unconditional upper tail for the pairing repair cost in every size. -/
noncomputable section
open scoped Classical
open Finset Real SlotsBF50 CellBI50
namespace TailBJ50
set_option maxHeartbeats 1900000
variable {V X Y I J : Type*} [Fintype V] [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {g : V → I} {f : I → ℕ} {n d m s t k : ℕ} {ℓ z a b c : ℝ}

open DefectBJ50 CancelBG50 ControlBH50

def loss (n d k : ℕ) : ℝ :=
  (6+2*(d:ℝ))*k^2*(1+log (2*(n:ℝ)*d+1))

lemma size {r u : ℕ} (hr : r ≤ 2*k^2) (hu : r*d=2*u) :
    (u:ℝ) ≤ (k:ℝ)^2*d := by
  have h : u ≤ k^2*d := by
    have ht := Nat.mul_le_mul_right d hr
    rw [hu,mul_assoc] at ht
    omega
  exact_mod_cast h

lemma price {n₀ m₀ r : ℕ}
    (h : n*d = 2*m) (hd : 0 < d) (hm : 0 < m) (hn₀ : n₀ ≤ n)
    (hm₀ : m₀ ≤ m) (hr : r ≤ 2*(Fintype.card I)^2) :
    PairedBH50.cost I n₀ m₀ + r*(d:ℝ)*log (2*m) ≤ loss n d (Fintype.card I) := by
  have hs : n₀ ≤ n*d := hn₀.trans (Nat.le_mul_of_pos_right _ hd)
  have ht := PairedBH50.estimate I n₀ m₀ (n*d) hs (by omega)
  rw [Nat.cast_mul,← mul_assoc] at ht
  have hu : (r:ℝ) ≤ 2*(Fintype.card I:ℝ)^2 := by exact_mod_cast hr
  have hp : 0 ≤ log (2*(m:ℝ)) := log_nonneg (by
    have hh : 1 ≤ (m:ℝ) := by exact_mod_cast hm
    linarith)
  have he : log (2*(m:ℝ)) ≤ 1+log (2*(n:ℝ)*d+1) := by
    have hh : (n:ℝ)*d=2*m := by exact_mod_cast h
    linarith only [log_le_log (by positivity : 0 < 2*(m:ℝ))
      (show 2*(m:ℝ) ≤ 2*(n:ℝ)*d+1 by linarith)]
  unfold loss
  linarith only [ht,mul_le_mul_of_nonneg_right hu
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) hp),
    mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*(Fintype.card I:ℝ)^2*d)]

theorem probability (I : Type*) [Fintype I] [Nonempty I]
    (hd : 0 < d) (h : Fintype.card V*d = 2*m)
    (H : Admissible (Fintype.card I) d ℓ) (hn : 2*(Fintype.card I)^2 ≤ Fintype.card V)
    (hr : 0 ≤ a) (ha : a ≤ 1/4) (v : ℝ) :
    prob (fun e : Deals V d m => v < (defects I e:ℝ)) ≤
      exp (loss (Fintype.card V) d (Fintype.card I) + 16*(Fintype.card V:ℝ)*d*a^2 +
        a*((Fintype.card I:ℝ)^2*d-v)) := by
  obtain ⟨n₀,m₀,s,t,r,u,H₀,hn₀,hr₀,hu,hm₀⟩ := SplitBJ50.divide hd h H hn
  have hm : 0 < m := by have := H₀.edges; omega
  have hh : Data (Fintype.card (Fin n₀)) d (Fintype.card I) m₀ s t ℓ := by simpa using H₀
  have he := PairedBH50.lower hh
  rw [Fintype.card_fin] at he
  have h₁ := ExtendBJ50.extend I hn₀ h H₀.order hu hm he
  refine (DefectBJ50.tail I h hr ha (v:=v) h₁).trans (exp_le_exp.mpr ?_)
  exact add_le_add (add_le_add_left
    (price h hd hm (by omega) (by omega) hr₀) _) (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (size hr₀ hu) v) hr)

end TailBJ50
#print axioms TailBJ50.probability
