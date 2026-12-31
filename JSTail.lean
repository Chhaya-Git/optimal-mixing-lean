module
public import JSTailMGF

@[expose] public section

/-! Step 4 of the empty-core bound. The experiment is independent across
all vertices of a single class, before conditioning on pool totals. The
bound on a class has an explicit constant and no asymptotic loss. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107.JSTail
open Real Finset JSCore
set_option maxHeartbeats 1450000

variable {q d n : ℕ} {p : Fin q → ℝ} {i : Fin q} {V : Type} [Fintype V] [DecidableEq V]

def tilt (d q : ℕ) : ℝ := fraction d q * d / q

def poolFloor (d : ℕ) (i : Fin q) (p : Fin q → ℝ) : Prop :=
  ∀ j, j ≠ i → 1 - fraction d q ≤ (q:ℝ)*p j

theorem parameters (hd : 0 < d) (hz : coreZone150 d q) :
    0 ≤ fraction d q ∧ 3*fraction d q ≤ 1 ∧
    2 ≤ tilt d q ∧ (d:ℝ)/q = log d + 5*tilt d q := by
  have hp : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (by have := hz.1; omega)
  have hl : 0 ≤ log (d:ℝ) := log_nonneg (by exact_mod_cast hd)
  have he : (d:ℝ)/q = log d + 5*tilt d q := by
    unfold tilt fraction
    field_simp
    ring
  refine ⟨(frac hd hz).1,?_,by linarith only [hz.2.1,he],he⟩
  unfold fraction
  linarith only [show 0 ≤ (q:ℝ)*log d / d by positivity]

theorem marked_class (hd : 0 < d) (hz : coreZone150 d q) (hp : Law p) :
    Law (marked (fraction d q) p) :=
  marked_law hp (parameters hd hz).1 (parameters hd hz).2.1

theorem miss_colour (hd : 0 < d) (hz : coreZone150 d q)
    (hp : Law p) (hf : poolFloor d i p) {j : Fin q} (hj : j ≠ i) :
    (1-marked (fraction d q) p (j,false))^d ≤ exp (-(log (d:ℝ)+tilt d q)) := by
  obtain ⟨ha,hu,_,he⟩ := parameters hd hz
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (by have := hz.1; omega)
  have hd' : 0 < (d:ℝ) := by positivity
  let u := marked (fraction d q) p (j,false)
  have h₁ : (q:ℝ)*u ≥ 1 - 4*fraction d q := by
    have h := mul_le_mul_of_nonneg_right (hf j hj) (sub_nonneg.mpr hu)
    change 1 - 4*fraction d q ≤ (q:ℝ)*(p j * (1-3*fraction d q))
    nlinarith only [h,sq_nonneg (fraction d q)]
  have h₂ : log (d:ℝ)+tilt d q ≤ d*u := by
    have hm := mul_le_mul_of_nonneg_left h₁ (div_pos hd' hq).le
    rw [show (d:ℝ)/q*((q:ℝ)*u)=d*u by field_simp] at hm
    have id : fraction d q * ((d:ℝ)/q) = tilt d q := by unfold tilt; ring
    linarith only [hm,he,id]
  have hl := marked_class hd hz hp
  have h₃ : u ≤ 1 := (single_le_sum (fun x _ => hl.nn x) (mem_univ (j,false))).trans_eq hl.total
  apply le_trans (pow_le_pow_left₀ (sub_nonneg.mpr h₃)
    (show 1-u ≤ exp (-u) by linarith only [add_one_le_exp (-u)]) d)
  rw [←exp_nat_mul,exp_le_exp]
  linarith only [h₂]

theorem vertex (hd : 0 < d) (hz : coreZone150 d q)
    (hp : Law p) (hf : poolFloor d i p) :
    mass (iid118 (V:=Fin d) (marked (fraction d q) p)) (vulnerable i) ≤
      fraction d q * exp (-tilt d q) := by
  apply (union_word (marked_class hd hz hp) i (exp_pos _).le
    (fun _ hj => miss_colour hd hz hp hf hj)).trans
  have ht := (parameters hd hz).2.2.1
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (by have := hz.1; omega)
  have hd' : 0 < (d:ℝ) := by positivity
  have hb : (q:ℝ)/d ≤ fraction d q := by
    have hh := (le_div_iff₀ hq).mp ht
    rw [div_le_iff₀ hd']
    linarith only [hh,hq]
  rw [neg_add,exp_add,exp_neg,exp_log hd',←mul_assoc,←div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hb (exp_pos _).le

def classLaw (d : ℕ) (p : Fin q → ℝ) :=
  iid118 (V:=V) (iid118 (V:=Fin d) (marked (fraction d q) p))

theorem class_mgf (hd : 0 < d) (hz : coreZone150 d q)
    (hp : Law p) (hf : poolFloor d i p) :
    (∑ w : V → Word q d, classLaw d p w * exp (tilt d q*(count (vulnerable i) w:ℝ))) ≤
      exp (fraction d q * Fintype.card V) :=
  rare_mgf (iid_law (marked_class hd hz hp)) _ (vertex hd hz hp hf)

theorem class_tail (hd : 0 < d) (hz : coreZone150 d q)
    (hp : Law p) (hf : poolFloor d i p) :
    mass (classLaw d p) (fun w : V → Word q d =>
      ⌈fraction d q*Fintype.card V⌉₊ ≤ count (vulnerable i) w) ≤
      exp (-(fraction d q * Fintype.card V)*(tilt d q-1)) :=
  rare_tail (iid_law (marked_class hd hz hp)) _ (by
    have := (parameters hd hz).2.2.1; linarith) (vertex hd hz hp hf)

/-- A class with at least n/(2q) vertices has failure exponent at least
n times one quarter of the full penalty in saving150. -/
theorem class_penalty (hd : 0 < d) (hz : coreZone150 d q)
    (hp : Law p) (hf : poolFloor d i p)
    (hn : (n:ℝ)/(2*q) ≤ Fintype.card V) :
    mass (classLaw d p) (fun w : V → Word q d =>
      ⌈fraction d q*Fintype.card V⌉₊ ≤ count (vulnerable i) w) ≤
      exp (-(n:ℝ)*(penalty150 d q / 4)) := by
  apply (class_tail hd hz hp hf).trans
  obtain ⟨ha,_,ht,_⟩ := parameters hd hz
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (by have := hz.1; omega)
  have he : (n:ℝ)*(penalty150 d q / 4) =
      (fraction d q * ((n:ℝ)/(2*q)))*(tilt d q/2) := by
    unfold tilt penalty150 fraction
    ring
  rw [exp_le_exp,neg_mul,neg_mul,neg_le_neg_iff,he]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hn ha)
    (by linarith only [ht]) (by linarith only [ht]) (by positivity)

end PaperB.Overlap107.JSTail
#print axioms PaperB.Overlap107.JSTail.parameters
#print axioms PaperB.Overlap107.JSTail.marked_class
#print axioms PaperB.Overlap107.JSTail.miss_colour
#print axioms PaperB.Overlap107.JSTail.vertex
#print axioms PaperB.Overlap107.JSTail.class_mgf
#print axioms PaperB.Overlap107.JSTail.class_tail
#print axioms PaperB.Overlap107.JSTail.class_penalty
