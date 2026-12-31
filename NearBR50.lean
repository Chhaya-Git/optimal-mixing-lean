module
public import ActivateBR50

@[expose] public section

/-! Bound the whole near part of a level with a single weighted test. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TiltBO50 ScalarBO50 BandsBR50 ActivateBR50
namespace NearBR50
set_option maxHeartbeats 1800000
variable {V : Type*} [Fintype V] {G : Network V}
    {a b p f g y u : V → ℝ} {X Y S T : Finset V}
    {n d m k q : ℕ} {ℓ r D A B L z : ℝ} {x w : V} {i j : ℤ}

def charge (G : Network V) (r : ℝ) (y u : V → ℝ) (x w : V) :=
  -(matrix G r x w*(y x*u x)*(y w*u w))*share (row u x) (row u w)

def near (G : Network V) (r : ℝ) (k : ℕ) (y u : V → ℝ) (x w : V) :=
  if |u w| ≤ k*scale (row u x) then charge G r y u x w else 0

omit [Fintype V] in
lemma support (hx : row u x=i) :
    (if row u x=i then near G r k y u x w else 0) =
      2*scale i^2 * (matrix G r x w * left i y u x * (active i y u w * right i k u w)) := by
  simp only [near,charge,hx,ite_true,left]
  have hp := pos i
  by_cases hl : scale i ≤ |u w|
  · by_cases hh : |u w| ≤ k*scale i
    · rw [ite_eq_left hh,active,ite_eq_left hl,right,ite_eq_left (And.intro hl hh)]
      field_simp
    simp [right,hh]
  by_cases hw : u w=0
  · simp [hw,active,right,show ¬scale i ≤ 0 by linarith]
  have ht : row u w < i := by
    by_contra! h
    exact hl ((monotone h).trans (low hw))
  have he : share i (row u w) = 0 := by
    rw [share,ite_eq_right (not_lt.mpr ht.le),ite_eq_right ht.ne']
  simp [active,hl,he]

lemma identity (G : Network V) (r : ℝ) (k : ℕ) (y u : V → ℝ) (i : ℤ) :
    (∑ x with row u x=i, ∑ w, near G r k y u x w) =
      2*scale i^2*form G r (left i y u) (fun w => active i y u w*right i k u w) := by
  rw [sum_filter,form,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : row u x=i
  · rw [ite_eq_left hx,mul_sum]
    exact sum_congr rfl fun w _ => by
      simpa only [ite_eq_left hx] using
        (support (G:=G) (r:=r) (k:=k) (y:=y) (w:=w) hx)
  simp [hx,left]

lemma scalar (G : Network V) (y u : V → ℝ) (i : ℤ) (k : ℕ)
    (hy : ∀ x, 0 ≤ y x) (hr : 0 ≤ r) (hl : 0 ≤ ℓ)
    (h : form G r (left i y u) (fun w => active i y u w*right i k u w) ≤
      cost ℓ r k (mass (left i y u)) (2*∑ w, active i y u w*right i k u w^2)
        (mass (left i y u)+∑ w, active i y u w)) :
    ∑ x with row u x=i, ∑ w, near G r k y u x w ≤
      2048*k*ℓ*(scale i^2*R y u i) + 4*(r/k)*P y u i*total y u := by
  rw [identity]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*scale i^2)).trans ?_
  rw [cost,mul_add]
  refine add_le_add ?_ ?_
  · linarith only [mul_le_mul_of_nonneg_left (small hy i u)
      (by positivity : 0 ≤ (k:ℝ)*ℓ*scale i^2)]
  have hp := pos i
  have hv : 0 ≤ total y u := sum_nonneg fun w _ => mul_nonneg (hy w) (sq_nonneg _)
  have hm : 0 ≤ mass (left i y u) := sum_nonneg fun _ _ => abs_nonneg _
  have he := mul_le_mul_of_nonneg_left (quadratic hy i k u)
    (by positivity : 0 ≤ 4*(r/k)*scale i^2*mass (left i y u))
  have hh : 4*(r/k)*scale i^2*mass (left i y u)*(total y u/scale i^2) =
      4*(r/k)*mass (left i y u)*total y u := by field_simp
  rw [hh] at he
  linarith only [he,mul_le_mul_of_nonneg_left (left_mass hy i u)
    (by positivity : 0 ≤ 4*(r/k)*total y u)]

end NearBR50
#print axioms NearBR50.scalar
