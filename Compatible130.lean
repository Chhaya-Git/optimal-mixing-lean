module
public import Sandwich130
public import Decorate130

@[expose] public section

/-! Count compatible labelled configurations at a fixed decoration, before averaging over the decorations. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {K V J : Type} [Fintype K] [Fintype V] {d q : ℕ}

def compatible130 (ρ : Equiv.Perm K) (f : V → Fin q × (Fin d → Fin q)) :=
  (univ.filter fun x : {x : system128 K V d // good128 x} =>
    agrees130 Prod.swap (ports115 f) (endpoints128 x.property ρ)).card

def volume130 (e : J × Bool ≃ V × Fin d) (ρ : Equiv.Perm K)
    (f : V → Fin q × (Fin d → Fin q)) :=
  ∑ x : {x : system128 K V d // good128 x},
    ((conditioned130 e Prod.swap (ports115 f) (endpoints128 x.property ρ)).card:ℝ)

theorem compatible_bounds130 (e : J × Bool ≃ V × Fin d) (ρ : Equiv.Perm K)
    (f : V → Fin q × (Fin d → Fin q)) (hf : ∀ v, validOne114 (f v).1 (f v).2)
    {L U : ℝ} (hl : 0 ≤ L)
    (hb : ∀ z, L + 2*Fintype.card K ≤
      ((univ.filter fun w => ports115 f w = ports115 f z).card:ℝ) ∧
      ((univ.filter fun w => ports115 f w = ports115 f z).card:ℝ) ≤ U) :
    let a := (compatible130 ρ f:ℝ) * choices130 e Prod.swap (ports115 f)
    L^(Fintype.card K) * volume130 e ρ f ≤ a ∧
      a ≤ U^(Fintype.card K) * volume130 e ρ f := by
  have hn (z : V × Fin d) : Prod.swap (ports115 f z) ≠ ports115 f z :=
    fun he => (hf z.1).1 z.2 (congrArg Prod.fst he)
  dsimp only
  rw [compatible130,←sum_boole,sum_mul,volume130,mul_sum,mul_sum]
  simp only [ite_mul,one_mul,zero_mul]
  have h (x : {x : system128 K V d // good128 x}) :=
    sandwich130 (U := U) e (show Function.Involutive (@Prod.swap (Fin q) (Fin q)) from fun _ => rfl)
      (ports115 f) (endpoints128 x.property ρ) hn hl (by
        intro z
        convert hb z using 6)
  exact ⟨sum_le_sum fun x _ => (h x).1,sum_le_sum fun x _ => (h x).2⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.compatible_bounds130
