module
public import ExtendBJ50

@[expose] public section

/-! A divisible block and its remainder in a regular pairing. -/
noncomputable section
open scoped Classical
open Finset Real SlotsBF50 CellBI50
namespace SplitBJ50
set_option maxHeartbeats 1900000
variable {V X Y I J : Type*} [Fintype V] [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {g : V → I} {f : I → ℕ} {n d m s t k : ℕ} {ℓ z a b c : ℝ}

open CancelBG50 ControlBH50

theorem divide (hd : 0 < d) (h : n*d = 2*m) (H : Admissible k d ℓ) (hn : 2*k^2 ≤ n) :
    ∃ n₀ m₀ s t r u, Data n₀ d k m₀ s t ℓ ∧ n₀+r=n ∧
      r ≤ 2*k^2 ∧ r*d=2*u ∧ m₀+u=m := by
  let b := 2*k*(k-1)
  have hk := H.min
  have hk' : 0 < k-1 := by omega
  have hp : 0 < b := by unfold b; positivity
  have hb : b ≤ 2*k^2 := by rw [pow_two,← mul_assoc];exact Nat.mul_le_mul_left _ (by omega)
  let z := n/b
  let r := n%b
  have hz : 0 < z := Nat.div_pos (hb.trans hn) hp
  let n₀ := b*z
  have he : n₀ + r = n := Nat.div_add_mod n b
  let s := 2*(k-1)*z
  let t := z*d
  let m₀ := k*(k-1)*t
  have hs : k*s=n₀ := by unfold s n₀ b; ring
  have ht : s*d=2*(k-1)*t := by unfold s t;ring
  have h₀ : n₀*d=2*m₀ := by unfold n₀ b m₀ t;ring
  have hm₀ : 0 < m₀ := by unfold m₀ t;positivity
  have hu : 2*m₀+r*d=2*m := by rw [← h₀,← add_mul,he,h]
  refine ⟨n₀,m₀,s,t,r,m-m₀,⟨H,by unfold n₀;positivity,hm₀,h₀,hs,rfl,ht⟩,
    he,(Nat.mod_lt _ hp).le.trans hb,by omega,by omega⟩

end SplitBJ50
#print axioms SplitBJ50.divide
