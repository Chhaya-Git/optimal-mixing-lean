module
public import Main126

@[expose] public section

/-! Finite-cell tests of a random variable. An event can be inserted
without paying for division by its probability. The cell formula retains
the value at zero even when the selected cells miss part of the event. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Filter
set_option maxHeartbeats 1400000
variable {Ω I : Type} [Fintype Ω] {p : Ω → ℝ}

def tested136 (p X : Ω → ℝ) (G : Ω → Prop) (f : ℝ → ℝ) :=
  ∑ w, if G w then p w * f (X w) else 0

def predict136 (Y : Ω → I) (S : Finset I) (r : I → ℝ) (w : Ω) :=
  if Y w ∈ S then r (Y w) else 0

def residual136 (p X : Ω → ℝ) (Y : Ω → I) (S : Finset I) (r : I → ℝ) :=
  ∑ w, p w * (X w - predict136 Y S r w)^2

def cells136 (a : I → ℝ) (S : Finset I) (r : I → ℝ) (A : I → Prop) (f : ℝ → ℝ) :=
  ∑ i ∈ S, if A i then a i * (f (r i) - f 0) else 0

theorem tested_bound136 (hp : Law p) (X W : Ω → ℝ) (G : Ω → Prop) (f : ℝ → ℝ)
    {L ε : ℝ} (hL : 0 ≤ L) (hf : ∀ x y, |f x - f y| ≤ L*|x-y|) (hε : 0 < ε) :
    |tested136 p X G f - tested136 p W G f| ≤
      L * (ε + (∑ w, p w * (X w - W w)^2)/ε) := by
  have he : L * (ε + (∑ w, p w * (X w - W w)^2)/ε) =
      ∑ w, p w * (L * (ε + (X w - W w)^2/ε)) := by
    simp only [mul_add, sum_add_distrib, ←sum_mul, hp.total, one_mul,
      mul_left_comm (p _) L, ←mul_sum, ←mul_div_assoc, ←sum_div]
  rw [he,tested136,tested136,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w _ => ?_)
  have hw := hp.nn w
  by_cases hg : G w
  · rw [ite_eq_left hg, ite_eq_left hg, ←mul_sub, abs_mul, abs_of_nonneg hw]
    apply mul_le_mul_of_nonneg_left _ hw
    refine (hf _ _).trans (mul_le_mul_of_nonneg_left ?_ hL)
    rw [← sub_le_iff_le_add', le_div_iff₀ hε]
    nlinarith [sq_nonneg (|X w - W w| - ε/2), sq_abs (X w - W w)]
  rw [ite_eq_right hg, ite_eq_right hg, sub_zero, abs_zero]
  positivity

theorem approx136 (hp : Law p) (X : Ω → ℝ) (G : Ω → Prop) (Y : Ω → I) (S : Finset I)
    (r : I → ℝ) (f : ℝ → ℝ) {L ε : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x y, |f x - f y| ≤ L*|x-y|) (hε : 0 < ε) :
    |tested136 p X G f - tested136 p (predict136 Y S r) G f| ≤
      L * (ε + residual136 p X Y S r / ε) :=
  tested_bound136 hp X _ G f hL hf hε

theorem projected136 (p : Ω → ℝ) (Y : Ω → I) (S : Finset I) (r : I → ℝ)
    (A : I → Prop) (f : ℝ → ℝ) :
    tested136 p (predict136 Y S r) (fun w => A (Y w)) f =
      (∑ w, if A (Y w) then p w else 0) * f 0 + cells136 (atom125 p Y) S r A f := by
  have h : cells136 (atom125 p Y) S r A f =
      ∑ w, if Y w ∈ S then p w * (if A (Y w) then f (r (Y w)) - f 0 else 0) else 0 := by
    rw [atom_sum125 p Y S (fun i => if A i then f (r i) - f 0 else 0)]
    simp only [cells136,mul_ite,mul_zero]
  rw [h, tested136, sum_mul, ←sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  by_cases hg : A (Y w) <;> by_cases hy : Y w ∈ S <;>
    simp [predict136,hg,hy,mul_sub]

variable {ι : Type} {l : Filter ι} {W : ι → Type} [∀ n, Fintype (W n)]
    {P X : ∀ n, W n → ℝ} {Y : ∀ n, W n → I} {a r : I → ℝ} {B : ℝ}

theorem residual_tendsto136 (S : Finset I)
    (hB : Tendsto (fun n => sq125 (P n) (X n)) l (nhds B))
    (hP : ∀ i, Tendsto (fun n => atom125 (P n) (Y n) i) l (nhds (a i)))
    (hQ : ∀ i, Tendsto (fun n => atom125 (shift125 (P n) (X n)) (Y n) i)
      l (nhds (a i*r i))) :
    Tendsto (fun n => residual136 (P n) (X n) (Y n) S r) l
      (nhds (B - ∑ i ∈ S, a i * (r i)^2)) := by
  have ht := tendsto_finsetSum S fun i _ =>
    ((hP i).mul_const ((r i)^2)).sub (((hQ i).const_mul 2).mul_const (r i))
  have he (i : I) : a i * (r i)^2 - 2*(a i*r i)*r i = -(a i*(r i)^2) := by ring
  simp only [he,sum_neg_distrib] at ht
  simp only [residual136,predict136,project125]
  rw [sub_eq_add_neg B]
  exact hB.add ht

theorem cells_tendsto136 (S : Finset I) (r : I → ℝ) (A : I → Prop) (f : ℝ → ℝ)
    (hP : ∀ i, Tendsto (fun n => atom125 (P n) (Y n) i) l (nhds (a i))) :
    Tendsto (fun n => cells136 (atom125 (P n) (Y n)) S r A f) l
      (nhds (cells136 a S r A f)) := by
  apply tendsto_finsetSum
  intro i _
  by_cases hi : A i
  · simp only [ite_eq_left hi]
    exact (hP i).mul_const _
  simp only [ite_eq_right hi]
  exact tendsto_const_nhds

theorem projected_tendsto136 (S : Finset I) (r : I → ℝ) (A : I → Prop) (f : ℝ → ℝ)
    (hP : ∀ i, Tendsto (fun n => atom125 (P n) (Y n) i) l (nhds (a i)))
    {u : ℝ} (hu : Tendsto (fun n => ∑ w, if A (Y n w) then P n w else 0) l (nhds u)) :
    Tendsto (fun n => tested136 (P n) (predict136 (Y n) S r) (fun w => A (Y n w)) f)
      l (nhds (u*f 0 + cells136 a S r A f)) := by
  simp_rw [projected136]
  exact (hu.mul_const _).add (cells_tendsto136 S r A f hP)

theorem limit_approx136 (S : Finset I) (A : I → Prop) (f : ℝ → ℝ)
    {L ε : ℝ} (hL : 0 ≤ L) (hf : ∀ x y, |f x - f y| ≤ L*|x-y|) (hε : 0 < ε)
    (hp : ∀ᶠ n in l, Law (P n))
    (hB : Tendsto (fun n => sq125 (P n) (X n)) l (nhds B))
    (hP : ∀ i, Tendsto (fun n => atom125 (P n) (Y n) i) l (nhds (a i)))
    (hQ : ∀ i, Tendsto (fun n => atom125 (shift125 (P n) (X n)) (Y n) i)
      l (nhds (a i*r i)))
    {u : ℝ} (hu : Tendsto (fun n => ∑ w, if A (Y n w) then P n w else 0) l (nhds u))
    {z η : ℝ} (hz : L * (ε + (B - ∑ i ∈ S, a i * (r i)^2)/ε) +
      |u*f 0 + cells136 a S r A f - z| < η) :
    ∀ᶠ n in l, |tested136 (P n) (X n) (fun w => A (Y n w)) f - z| < η := by
  have hr := (((residual_tendsto136 S hB hP hQ).div_const ε).const_add ε).const_mul L
  have ht := ((projected_tendsto136 S r A f hP hu).sub_const z).abs
  filter_upwards [hp,(hr.add ht).eventually (gt_mem_nhds hz)] with n hn hb
  refine lt_of_le_of_lt ?_ hb
  refine (abs_sub_le _ (tested136 (P n) (predict136 (Y n) S r)
    (fun w => A (Y n w)) f) _).trans ?_
  exact add_le_add_left (approx136 hn (X n) _ (Y n) S r f hL hf hε) _

end PaperB.Overlap107
#print axioms PaperB.Overlap107.tested_bound136
#print axioms PaperB.Overlap107.approx136
#print axioms PaperB.Overlap107.projected136
#print axioms PaperB.Overlap107.residual_tendsto136
#print axioms PaperB.Overlap107.cells_tendsto136
#print axioms PaperB.Overlap107.projected_tendsto136
#print axioms PaperB.Overlap107.limit_approx136
