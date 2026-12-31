module
public import All91

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Penalty87
open Real Finset EnsembleY50
variable {V : Type*} [Fintype V]

/-- Number of steps in the palette deletion, equal to ceil(3q/4). -/
def deletionLimit (q : ℕ) := (3*q+3)/4

/-- Section 7(a). None represents the exterior of the coloured set.
The graph may determine all four objects c, F, Z and j. The membership
of coloured vertices of Z in F is unrestricted. -/
def countA (d q : ℕ) (ℓ C₀ B : ℝ) (G : Network V) : Prop :=
  ∀ j : ℕ, j < deletionLimit q →
  ∀ (c : V → Option (Fin (q-j))) (F Z : Finset V),
    (∀ x, c x ≠ none → ∀ y ∈ G.nb x, c y ≠ c x) →
    (∀ x ∉ Z, x ∈ F ↔ movable G c none Z x) →
    (∀ x ∈ F, c x ≠ none) →
    (Z.card:ℝ) ≤ Fintype.card V/((d:ℝ)*ℓ^10) →
    let t := 1 - fractionOf (exterior c none)
    let f := (F.card:ℝ)/(t*Fintype.card V)
    1-C₀/ℓ ≤ t → t ≤ 1-(j:ℝ)/deletionLimit q →
    1/((q:ℝ)*ℓ^2) ≤ f ∧
      (f ≤ 1/(20*(1+2*B)) → B*f*ℓ*Fintype.card V < releaseCount G c none F Z ℓ)

theorem all_to_count [Nonempty V] {d Q : ℕ} {ℓ C₀ B : ℝ} (hQ : 32 ≤ Q)
    (G : Network V) (hp : allPalettes d Q ℓ C₀ B G) : countA d (Q+1) ℓ C₀ B G := by
  intro j hj
  have hjq : j < Q := by unfold deletionLimit at hj; omega
  have hq : 0 < (deletionLimit (Q+1):ℝ) := Nat.cast_pos.mpr (by omega)
  have hm : (Q-j) ∈ Icc 1 Q := mem_Icc.mpr ⟨by omega,by omega⟩
  have h := hp (Q-j) hm
  rw [show Q+1-j = Q-j+1 by omega]
  intro c F Z proper moves inside budget t f hlow hhi
  have hu : fractionOf (exterior c none) ≤ C₀/ℓ := by unfold t at hlow; linarith
  have hd : (j:ℝ) / deletionLimit (Q+1) ≤ fractionOf (exterior c none) := by
    unfold t at hhi
    linarith
  have he : (Q:ℝ) - ((Q-j:ℕ):ℝ) ≤
      (deletionLimit (Q+1):ℝ)*fractionOf (exterior c none) := by
    rw [Nat.cast_sub hjq.le,sub_sub_cancel,mul_comm]
    exact (div_le_iff₀ hq).mp hd
  have hn : (0:ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have ht : t*Fintype.card V = (Fintype.card V:ℝ) - (exterior c none).card := by
    unfold t fractionOf
    rw [sub_mul,one_mul,div_mul_cancel₀ _ hn.ne']
  unfold f
  rw [ht,Nat.cast_add,Nat.cast_one]
  exact h c F Z proper moves inside hu he budget

end PaperB.Penalty87
#print axioms PaperB.Penalty87.all_to_count
