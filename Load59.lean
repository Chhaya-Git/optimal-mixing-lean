module
public import Insert59

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Trim59
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}


open Local56 Independent44 Lift52
open Star53 (act)
variable {C : Type*} {G N : Network V} {S : V → Finset C}
    {i : C} {t : LState G S} {x y : V} {b z : ℝ} {s r : Space i t}
    {F : Space i t → V → ℝ}

open Rows55
variable {D : Finset V} {U : Finset V}

open Next57
variable {H : ℝ} {w : Space i t → ℝ}

variable {v : V} {W : V → V → ℝ} {R h : ℝ}

def sumA (b : ℝ) (y : V) (s : Space i t) :=
  if available i t s.val y then k G (Star53.act b t) (available i t s.val) y else 0

lemma pieces (F : Space i t → V → ℝ) (b : ℝ) (x y : V) (s : Space i t) :
    ∑ v ∈ G.nb y, piece b F x y v s = sumA b y s * F s x ^2 := by
  by_cases h : available i t s.val y <;> simp [piece,h,sumA,k,load,sum_mul]

lemma outside (hb : 0 < b) (hs : Supported F) (x y : V) (h : y ∈ G.nb x)
    (hw : weightOK G W) :
    let μ := mass b i t
    let D := G.nb y \ ball G x
    mean μ (fun s => ∑ v ∈ D, piece b F x y v s) ≤
      2 * mean μ (fun s => work F b W s x) + 2 * mean μ (fun s => F s x ^ 2) := by
  intro μ D
  have a := sum_le_sum (s:=D) fun v hv => transport hb hs (mem_sdiff.mp hv).1 x
  rw [sum_add_distrib,←mul_sum,←mul_sum,many,many,many] at a
  refine a.trans (add_le_add (mul_le_mul_of_nonneg_left
    (mono (fun j => (pos hb j).le) ?_) (by norm_num)) (mul_le_mul_of_nonneg_left
    (mono (fun j => (pos hb j).le) ?_) (by norm_num)))
  · intro s
    have d : D ⊆ univ.erase x := fun v hv => mem_erase.mpr
      ⟨fun e => (mem_sdiff.mp hv).2 (by rw [e];exact mem_insert_self _ _),mem_univ _⟩
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg d
      (fun v _ _ => mul_nonneg (hw.1 x v) (gnn hb F x v s)))
    refine sum_le_sum fun v hv => le_mul_of_one_le_left (gnn hb F x v s) ?_
    exact hw.2 x y h v (mem_sdiff.mp hv).1 fun e => (mem_sdiff.mp hv).2 (mem_insert_of_mem e)
  exact fun s => one_hit y s (F s x)

lemma inside (hb : 0 < b) (x y : V) (s : Space i t)
    (h : ∑ v ∈ G.nb y ∩ ball G x, Star53.act b t v ≤ 1) (F : Space i t → V → ℝ) :
    ∑ v ∈ G.nb y ∩ ball G x, piece b F x y v s ≤ F s x ^ 2 := by
  refine le_trans ?_ (mul_le_of_le_one_left (sq_nonneg _) h)
  rw [sum_mul]
  refine sum_le_sum fun v _ => ?_
  have a : 0 ≤ Star53.act b t v := (rate_pos hb v t).le
  unfold piece
  split
  · exact mul_le_mul_of_nonneg_right (by split; exact le_rfl; exact a) (sq_nonneg _)
  exact mul_nonneg a (sq_nonneg _)

end Trim59
