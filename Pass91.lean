module
public import Outside91
public import Allowance91

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Penalty87
open Finset Real EnsembleY50
variable {V α : Type*} [Fintype V] [Fintype α] [DecidableEq α] [Nonempty V]
    {d M Q m : ℕ} {ℓ C₀ B z : ℝ}

/-- The two assertions of §7(a) simultaneously for every partial colouring
with this alphabet. On Z the set F may flag any coloured vertices. -/
def countProperty (d Q m : ℕ) (ℓ C₀ B : ℝ) (blank : α) (G : Network V) : Prop :=
  ∀ (c : V → α) (F Z : Finset V),
    (∀ x, c x ≠ blank → ∀ y ∈ G.nb x, c y ≠ c x) →
    (∀ x ∉ Z, x ∈ F ↔ movable G c blank Z x) →
    (∀ x ∈ F, c x ≠ blank) →
    fractionOf (exterior c blank) ≤ C₀/ℓ →
    (Q:ℝ)-m ≤ (((3*(Q+1)+3)/4 : ℕ):ℝ)*fractionOf (exterior c blank) →
    (Z.card:ℝ) ≤ Fintype.card V/((d:ℝ)*ℓ^10) →
    let f := (F.card:ℝ)/((Fintype.card V:ℝ)-(exterior c blank).card)
    1/(((Q:ℝ)+1)*ℓ^2) ≤ f ∧
      (f ≤ 1/(20*(1+2*B)) → B*f*ℓ*Fintype.card V < releaseCount G c blank F Z ℓ)

def exceptionCap (V : Type*) [Fintype V] (d Q : ℕ) (ℓ : ℝ) :=
  allowance (Fintype.card V) d ((Q:ℝ)+1) ℓ

theorem CountSetup.passes (a : CountSetup V α d M Q m ℓ C₀ B (exceptionCap V d Q ℓ))
    (hc : 20*C₀ ≤ ℓ) (hz : 20*exceptionCap V d Q ℓ ≤ Fintype.card V)
    (blank : α) (G : Network V) (spec : Centred45.residual G d)
    (good : ¬counted d Q m ℓ C₀ B (exceptionCap V d Q ℓ) blank G) :
    countProperty d Q m ℓ C₀ B blank G := by
  intro c F Z proper moves inside outside deficit budget f
  have hn : (0:ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hu : fractionOf (exterior c blank) < 1 :=
    outside.trans_lt ((div_lt_one a.pos).mpr (by linarith only [hc,a.pos]))
  have he : ((exterior c blank).card:ℝ) < Fintype.card V :=
    (div_lt_one hn).mp hu
  apply a.conclusion hc hz G spec c blank F Z good proper moves inside outside deficit
    (add_le_add budget le_rfl) f
  exact (div_mul_cancel₀ _ (sub_pos.mpr he).ne').symm

theorem uniform_sub {V : Type*} [Fintype V] (d : ℕ) {P R : Network V → Prop}
    (sub : ∀ G, P G → R G) : uniform d P ≤ uniform d R := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  exact card_le_card fun G h =>
    mem_filter.mpr ⟨(mem_filter.mp h).1,sub G (mem_filter.mp h).2⟩

end PaperB.Penalty87
#print axioms PaperB.Penalty87.CountSetup.passes
#print axioms PaperB.Penalty87.uniform_sub
