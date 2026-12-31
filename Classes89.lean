module
public import Table89

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Penalty87
open Finset Real HistBE50 ModeBE50
variable {V α : Type*} [Fintype V] [DecidableEq α] [Fintype α]
    (G : Network V) (d : ℕ) (c : V → α) (F Y : Finset V) (R : V → Finset α)

def classScore (z : V) :=
  let t := profile c F Y
  let W := slice (Positions d t z) (tableRow G t z)
  (∑ g ∈ W, ∏ v : ↥(sourceClass t z), wordScore (R v) (fun j => observe (g (v,j)))) / W.card

def classCost (z : V) :=
  price (α × Bool × Bool) (Fintype.card (Positions d (profile c F Y) z))

def singleScore (z : V) :=
  let t := profile c F Y
  tiltedHit (labelMass G d t c z) (flexMass G d t c F z) d (R z)

theorem class_nonneg (z : V) : 0 ≤ classScore G d c F Y R z :=
  div_nonneg (sum_nonneg fun _ _ => prod_nonneg fun _ _ => wordScore_nonneg _ _)
    (Nat.cast_nonneg _)

theorem class_le (hd : 0 < d) (reg : ∀ z, (G.nb z).card = d) (z : V) :
    classScore G d c F Y R z ≤ exp (classCost d c F Y z) *
      ∏ x ∈ sourceClass (profile c F Y) z, singleScore G d c F Y R x := by
  let t := profile c F Y
  have hn : 0 < Fintype.card (Positions d t z) := by
    simp only [Positions,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe]
    exact Nat.mul_pos (source_pos t z) hd
  refine (histogram_test_upper (table_total G d t z reg) hn observe _ _
    (fun v : ↥(sourceClass t z) => R v) (table_marked G d z c F Y)).trans_eq ?_
  congr 1
  conv_rhs => rw [← Finset.prod_attach]
  apply prod_congr rfl
  intro x _
  have h : t x = t z := by
    have hx := x.property
    simp only [sourceClass,mem_filter,mem_univ,true_and] at hx
    exact hx
  have he : sourceClass t x = sourceClass t z := by unfold sourceClass; rw [h]
  unfold singleScore labelMass flexMass rowMean
  simp only [t] at he
  simp only [t,he]

/-- Conditional score for each tested class multiplied over the distinct
source types. Each full histogram is charged exactly once. -/
theorem classes_le [Nonempty V] (hd : 0 < d) (reg : ∀ z, (G.nb z).card = d) :
    let t := profile c F Y
    let rep := Function.invFun t
    (∏ i ∈ Y.image t, classScore G d c F Y R (rep i)) ≤
      exp (∑ i ∈ Y.image t, classCost d c F Y (rep i)) *
        ∏ x ∈ Y, singleScore G d c F Y R x := by
  intro t rep
  have he (i) (hi : i ∈ Y.image t) :
      sourceClass t (rep i) = Y.filter (fun x => t x = i) := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    have ht : t (rep (t z)) = t z := Function.invFun_eq ⟨z,rfl⟩
    ext x
    simp only [sourceClass,mem_filter,mem_univ,true_and,ht]
    refine ⟨fun h => ⟨?_,h⟩,fun h => h.2⟩
    have hh := congrArg (fun a => a.2.2) h
    simpa [t,profile,hz] using hh
  apply (prod_le_prod₀ (s := Y.image t)
    (fun i _ => class_nonneg G d c F Y R (rep i))
    (fun i _ => class_le G d c F Y R hd reg (rep i))).trans_eq
  rw [prod_mul_distrib,← Real.exp_sum]
  congr 1
  refine Eq.trans ?_ (prod_fiberwise_of_maps_to
    (fun x hx => mem_image_of_mem t hx : ∀ x ∈ Y, t x ∈ Y.image t)
    (singleScore G d c F Y R))
  exact prod_congr rfl fun i hi => by rw [show sourceClass (profile c F Y) (rep i) = _ from he i hi]

end PaperB.Penalty87
#print axioms PaperB.Penalty87.class_le
#print axioms PaperB.Penalty87.classes_le
