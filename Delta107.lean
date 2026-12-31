module
public import RetainStep107
public import CountLarge107
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1600000
variable {q : ℕ} {t w v : Cell q → ℝ} {x : Fin q → Fin q → ℝ} {a : Cell q}

def deltaSq (t : Cell q → ℝ) := ∑ b, (t b - lineRow t b.1 * lineCol t b.2)^2
def distSq (t w : Cell q → ℝ) := ∑ b, (t b - w b)^2

private theorem tensor_sq (f g : Fin q → ℝ) :
    (∑ b : Cell q, (f b.1*g b.2)^2) = (∑ i, f i^2)*(∑ j, g j^2) := by
  rw [Fintype.sum_prod_type,sum_mul]
  simp only [mul_pow,←mul_sum]

theorem delta_product (t : Cell q → ℝ) (u r : Fin q → ℝ)
    (hu : ∑ i, u i = 1) (hr₀ : ∑ j, r j = 1) {B D : ℝ}
    (hb : (q:ℝ)*(∑ j, (lineCol t j)^2) ≤ B)
    (hd : (q:ℝ)*(∑ i, (u i)^2) ≤ D) :
    deltaSq t ≤ 3*(1+B+D)*distSq t (fun b => u b.1*r b.2) := by
  let w : Cell q → ℝ := fun b => u b.1*r b.2
  have hr : (∑ i, (lineRow t i-u i)^2) ≤ q*distSq t w := by
    rw [distSq,Fintype.sum_prod_type,mul_sum]
    refine sum_le_sum fun i _ => ?_
    simpa only [lineRow,w,sum_sub_distrib,←mul_sum,hr₀,mul_one,card_univ,Fintype.card_fin]
      using (sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun j => t (i,j)-w (i,j)))
  have hc : (∑ j, (lineCol t j-r j)^2) ≤ q*distSq t w := by
    rw [distSq,Fintype.sum_prod_type,sum_comm (f:=fun i j => (t (i,j)-w (i,j))^2),mul_sum]
    refine sum_le_sum fun j _ => ?_
    simpa only [lineCol,w,sum_sub_distrib,←sum_mul,hu,one_mul,card_univ,Fintype.card_fin]
      using (sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun i => t (i,j)-w (i,j)))
  have h (b : Cell q) : (t b - lineRow t b.1 * lineCol t b.2)^2 ≤
      3*((t b-w b)^2 + ((lineRow t b.1-u b.1)*lineCol t b.2)^2 +
        (u b.1*(lineCol t b.2-r b.2))^2) := by
    generalize e : t b-w b = p
    generalize e' : (lineRow t b.1-u b.1)*lineCol t b.2 = y
    generalize e'' : u b.1*(lineCol t b.2-r b.2) = s
    rw [show t b - lineRow t b.1*lineCol t b.2 = p-y-s by
      rw [←e,←e',←e'']; unfold w; ring]
    linarith only [sq_nonneg (p+y),sq_nonneg (p+s),sq_nonneg (y-s)]
  have h' := sum_le_sum (s:=univ) fun b _ => h b
  rw [←mul_sum,sum_add_distrib,sum_add_distrib,
    tensor_sq (fun i => lineRow t i-u i) (lineCol t),
    tensor_sq u (fun j => lineCol t j-r j)] at h'
  have hn : 0 ≤ distSq t w := sum_nonneg fun _ _ => sq_nonneg _
  change _ ≤ 3*(1+B+D)*distSq t w
  refine h'.trans ?_
  change 3*(distSq t w + _ + _) ≤ _
  linarith only [mul_le_mul_of_nonneg_right hr (show 0 ≤ ∑ j, (lineCol t j)^2 by positivity),
    mul_le_mul_of_nonneg_left hc (show 0 ≤ ∑ i, u i^2 by positivity),
    mul_le_mul_of_nonneg_right hb hn, mul_le_mul_of_nonneg_right hd hn]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.delta_product
