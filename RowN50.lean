module
public import MomentN50

@[expose] public section

/-! Second moment of one degree on the uniform fixed-size layer. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 EdgesT50 GraphY50 DegreeY50 SliceY50 EnsembleY50 CountY50
namespace RowN50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {D F : Links V} {G : Network V}
  {T A B : Finset V} {a b g x y z w v : V} {d n k t m : ℕ} {ℓ p u r : ℝ}

open MomentN50

def row (v : V) := (univ.erase v).image (key v)

lemma sub (v : V) : row v ⊆ GraphY50.all V := by
  intro e he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp he
  exact GraphY50.mem.mpr (mem_erase.mp hx).1.symm

lemma size (v : V) : (row v).card = Fintype.card V - 1 := by
  rw [row,card_image_of_injective _ (EdgesT50.inj v),card_erase_of_mem (mem_univ _),card_univ]

lemma hit_deg (D : Links V) (v : V) : hit (row v) D = deg D v := by
  have hu : (univ.erase v).filter (fun x => key v x ∈ D) = (graphOf D).nb v := by
    ext x
    simp [edgeOf]
  rw [hit,row,sum_image (EdgesT50.inj v).injOn,deg,← hu]
  conv_rhs => rw [← mul_one (((univ.erase v).filter (fun x => key v x ∈ D)).card:ℝ),
    ← nsmul_eq_mul,← sum_const]
  rw [sum_filter]
  exact sum_congr rfl fun x _ => by by_cases h : key v x ∈ D <;> simp [ind,h]

variable (hd : 0 < d) (hn : 8*(d+1) ≤ Fintype.card V) (h : Fintype.card V*d = 2*m)
include hd hn h

lemma budget : 2 ≤ m ∧ m ≤ (GraphY50.all V).card := by
  have hh := DegreeY50.complete (V:=V)
  have ht := Nat.le_mul_of_pos_right (Fintype.card V) hd
  have he := Nat.mul_le_mul_left (Fintype.card V) (by omega : d ≤ Fintype.card V-1)
  omega

lemma average (v : V) :
    (d:ℝ) = (row v).card*((m:ℝ)/(GraphY50.all V).card) := by
  have hs := budget hd hn h
  have hp : 0 < (GraphY50.all V).card := by omega
  have hv : 0 < (Fintype.card V:ℝ) := by exact_mod_cast (show 0 < Fintype.card V by omega)
  have he : 2*((GraphY50.all V).card:ℝ) = Fintype.card V*((Fintype.card V-1:ℕ):ℝ) :=
    by exact_mod_cast DegreeY50.complete (V:=V)
  have hh : Fintype.card V*(d:ℝ) = 2*m := by exact_mod_cast h
  rw [size,← mul_div_assoc,eq_div_iff (by positivity)]
  apply mul_left_cancel₀ hv.ne'
  linarith only [congrArg (fun x => x*(m:ℝ)) he,
    congrArg (fun x => x*((GraphY50.all V).card:ℝ)) hh]

theorem variance (v : V) :
    (∑ D ∈ layer V m, ((deg D v:ℝ)-d)^2) ≤ (layer V m).card * (d:ℝ) := by
  obtain ⟨hm,hk⟩ := budget hd hn h
  simpa only [hit_deg,layer] using MomentN50.variance hm hk (sub v) (average hd hn h v)

end RowN50
#print axioms RowN50.variance
