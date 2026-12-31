module
public import Walk129

@[expose] public section

/-! Select distinct cycle supports by length, then select an initial
outgoing port independently for each selected support. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1800000

def family129 {B V : Type} {d : ℕ} {j : B → ℕ} (p : V × Fin d → V × Fin d)
    (x : ∀ b, tour127 V d (j b)) :=
  (∀ b, runs127 p (x b)) ∧ Function.Injective (fun b => support127 (x b))

variable {V : Type} [Fintype V] {d : ℕ}

private abbrev Families129 (p : V × Fin d → V × Fin d) (j r : ℕ) :=
  {x : Fin r → tour127 V d j // family129 (j:=fun _ => j) p x}

private def supports129 (p : V × Fin d → V × Fin d) (j r : ℕ)
    (x : Families129 p j r) : Fin r ↪ ↥(cycles127 p j) where
  toFun t := ⟨support127 (x.val t),mem_image.mpr
    ⟨x.val t,mem_filter.mpr ⟨mem_univ _,x.property.1 t⟩,rfl⟩⟩
  inj' := fun _ _ h => x.property.2 (congrArg Subtype.val h)

private def chosen129 (p : V × Fin d → V × Fin d) (j r : ℕ)
    (s : Fin r ↪ ↥(cycles127 p j)) :
    {x : Families129 p j r // supports129 p j r x = s} ≃
      ((i : Fin r) → {y : tour127 V d j // runs127 p y ∧ support127 y = (s i).val}) where
  toFun x i := ⟨x.val.val i,x.val.property.1 i,
    congrArg (fun g : Fin r ↪ ↥(cycles127 p j) => (g i).val) x.property⟩
  invFun y := ⟨⟨fun i => (y i).val,fun i => (y i).property.1, by
    intro i k h
    apply s.injective
    exact Subtype.ext (((y i).property.2.symm.trans h).trans (y k).property.2)⟩,
    Function.Embedding.ext fun i => Subtype.ext (y i).property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem block129 (p : V × Fin d → V × Fin d) (hp : Function.Involutive p)
    (j r : ℕ) :
    Fintype.card (Families129 p j r) = (cycles127 p j).card.descFactorial r * (2*(j+1))^r := by
  have he (s : Fin r ↪ ↥(cycles127 p j)) :
      Fintype.card {x : Families129 p j r // supports129 p j r x = s} = (2*(j+1))^r := by
    rw [Fintype.card_congr (chosen129 p j r s),Fintype.card_pi]
    have hi (i : Fin r) : Fintype.card {y : tour127 V d j //
        runs127 p y ∧ support127 y = (s i).val} = 2*(j+1) := by
      rw [Fintype.card_subtype]
      exact fiber127 hp (s i).property
    simp only [hi,prod_const,card_univ,Fintype.card_fin]
  have ht : Set.MapsTo (supports129 p j r) ↑(univ : Finset (Families129 p j r))
      ↑(univ : Finset (Fin r ↪ ↥(cycles127 p j))) := fun _ _ => mem_univ _
  rw [←card_univ,card_eq_sum_card_fiberwise ht]
  have he' (s : Fin r ↪ ↥(cycles127 p j)) :
      (univ.filter fun x => supports129 p j r x = s).card = (2*(j+1))^r := by
    rw [←Fintype.card_subtype]
    exact he s
  simp only [he',sum_const,card_univ,smul_eq_mul,Fintype.card_embedding_eq,
    Fintype.card_fin,Fintype.card_coe]

private def lengths129 (p : V × Fin d → V × Fin d) (k : ℕ) (r : Fin k → ℕ) :
    {x : (b : Σ i : Fin k, Fin (r i)) → tour127 V d b.1.val //
      family129 (j := fun b : Σ i : Fin k, Fin (r i) => b.1.val) p x} ≃
    ((i : Fin k) → Families129 p i.val (r i)) where
  toFun x i := ⟨fun t => x.val ⟨i,t⟩,fun t => x.property.1 ⟨i,t⟩,by
    intro s t he
    have hh : (⟨i,s⟩ : Σ i : Fin k, Fin (r i)) = ⟨i,t⟩ := x.property.2 he
    exact eq_of_heq (Sigma.mk.inj hh).2⟩
  invFun y := ⟨fun b => (y b.1).val b.2,fun b => (y b.1).property.1 b.2,by
    rintro ⟨i,s⟩ ⟨k,t⟩ he
    change support127 ((y i).val s) = support127 ((y k).val t) at he
    have hc := congrArg Finset.card he
    rw [support_card127 ((y i).property.1 s).1,
      support_card127 ((y k).property.1 t).1] at hc
    change 2*(i.val+1) = 2*(k.val+1) at hc
    have hik : i = k := Fin.ext (by omega)
    subst k
    have hst : s = t := (y i).property.2 he
    rw [hst]⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem select129 (V : Type) [Fintype V] {d : ℕ} (p : V × Fin d → V × Fin d)
    (hp : Function.Involutive p) (k : ℕ) (r : Fin k → ℕ) :
    (univ.filter (fun x : ∀ b : Σ i : Fin k, Fin (r i), tour127 V d (b.1.val) =>
      family129 (j := fun b : Σ i : Fin k, Fin (r i) => b.1.val) p x)).card =
    ∏ i : Fin k, ((cycles127 p i.val).card.descFactorial (r i) *
      (2*(i.val+1))^(r i)) := by
  rw [←Fintype.card_subtype,Fintype.card_congr (lengths129 p k r),Fintype.card_pi]
  exact prod_congr rfl fun i _ => block129 p hp i.val (r i)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.family129
#print axioms PaperB.Overlap107.select129
