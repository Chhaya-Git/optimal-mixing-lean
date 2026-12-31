module
public import Sum57

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Next57
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}


open Local56 Independent44 Lift52
open Star53 (act)
variable {C : Type*} {G N : Network V} {S : V → Finset C}
    {i : C} {t : LState G S} {x y : V} {b z : ℝ} {s r : Space i t}
    {F : Space i t → V → ℝ}

open Rows55
variable {D : Finset V} {U : Finset V}

lemma row (g : regular G N) (hb : 0 < b) {w : V → V → ℝ} (hw : weightOK G w)
    (hs : Supported F) (x : V) (hl : Star53.act b t x ≤ 1) :
    let μ := mass b i t
    mean μ (fun j => ∑ y ∈ N.nb x, cost N F b x y j) ≤
       6 * mean μ (fun j => work F b w j x) := by
  intro μ
  have v := sum_le_sum (s:=N.nb x) fun y hy => branch g hy hb hl hs
  rw [many,← mul_sum,many] at v
  exact v.trans (mul_le_mul_of_nonneg_left (mono (fun j => (pos hb j).le)
    (fun j => sum_price g hb hw F j x)) (by norm_num))

theorem all (g : regular G N) (hb : 0 < b) {w : V → V → ℝ} (hw : weightOK G w)
    (hs : Supported F) (hl : ∀ x, Star53.act b t x ≤ 1) :
    let μ := mass b i t
    let a := Star53.act b t
    mean μ (I (data F b) a N) ≤ 6 * mean μ (fun s => ∑ x, a x * work F b w s x) := by
  intro μ a
  have e : I (data F b) a N =
      fun j => ∑ x, a x * (∑ y ∈ N.nb x, cost N F b x y j) := by
    funext j
    simp only [I,loss,data,edges,cost,area,mul_sum,mul_assoc,a]
    rfl
  rw [e,← many,← many,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [scalar,scalar,mul_left_comm (6:ℝ)]
  exact mul_le_mul_of_nonneg_left (row g hb hw hs x (hl x)) (rate_pos hb x t).le


end Next57
