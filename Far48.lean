module
public import Bridge48

@[expose] public section

/-! Replace the marked resolvent between distant centres by the tail
of an ordinary resolvent, with one deterministic majorant at each end. -/
noncomputable section
open scoped Classical
open Finset Real PaperB PaperB.Middle Locality45 Series48 Resolve45 Bridge48
namespace Far48
set_option maxHeartbeats 2000000
variable {V : Type*} [Fintype V] {G : Network V} {x z : V}
  {L Z M Y D W : V → V → ℝ}

def weight (G : Network V) (D W M Y : V → V → ℝ) (x z : V) : ℝ :=
  ∑ i ∈ Near48.ball G 6 x, W x i *
    ∑ u, D i u * ∑ v, tail M Y 13 u v *
      ∑ j ∈ Near48.ball G 12 z, D v j * W z j

theorem replacement (far : ¬ reach G 32 x z)
    (hl : ∀ i j, 0 ≤ L i j) (hm : ∀ i j, 0 ≤ M i j)
    (hs : ∀ i j, j ∉ G.nb i → L i j = 0)
    (ht : ∀ i j, j ∉ G.nb i → M i j = 0)
    (hr : Resolvent L Z) (hy : Resolvent M Y)
    (eq : ∀ i j, outside (Near48.ball G 6 x) (Near48.ball G 12 z) i →
      outside (Near48.ball G 6 x) (Near48.ball G 12 z) j → L i j = M i j)
    (hd : ∀ i j, L i j ≤ D i j) (hw : ∀ i j, Z i j ≤ W i j) :
    Z x z ≤ weight G D W M Y x z := by
  let A := Near48.ball G 6 x
  let B := Near48.ball G 12 z
  have left {i} (hi : i ∈ A) : reach G 6 x i := (mem_filter.mp hi).2
  have right {j} (hj : j ∈ B) : reach G 12 z j := (mem_filter.mp hj).2
  have dis : ∀ i ∈ A, i ∉ B :=
    fun i hi hj => far (mono (by norm_num) (join (left hi) (Bridge48.reverse (right hj))))
  have sep : ∀ i ∈ A, ∀ j ∈ B, L i j = 0 := by
    intro i hi j hj
    exact hs i j (fun h => far (mono (by norm_num)
      (join (step (left hi) ((G.sym _ _).mp h)) (Bridge48.reverse (right hj)))))
  have hx : x ∈ A := mem_filter.mpr ⟨mem_univ _, mono (by norm_num)
    ((reach_zero G x x).mpr rfl)⟩
  have hz : z ∈ B := mem_filter.mpr ⟨mem_univ _, mono (by norm_num)
    ((reach_zero G z z).mpr rfl)⟩
  have dn i j := (hl i j).trans (hd i j)
  have wn i j := (hr.nn i j).trans (hw i j)
  let g := lastEdge L Z A B z
  let b := fun v => ∑ j ∈ B, D v j * W z j
  have bn v : 0 ≤ b v := sum_nonneg fun j _ => mul_nonneg (dn _ _) (wn _ _)
  have gn v : 0 ≤ g v := by
    unfold g lastEdge
    split
    · exact sum_nonneg fun j _ => mul_nonneg (hl _ _) (hr.nn _ _)
    · exact le_rfl
  have tn := tail_nn hm hy.nn 13
  have last i (hi : i ∈ A) u (hu : u ∈ G.nb i) v :
      Y u v * g v ≤ tail M Y 13 u v * b v := by
    unfold g lastEdge b
    split_ifs
    · rw [mul_sum, mul_sum]
      refine sum_le_sum fun j hj => ?_
      by_cases hv : v ∈ G.nb j
      · rw [long hy ht 12 u v (gap far (left hi) (right hj) hu hv), hr.sym j z]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hd _ _) (hw _ _) (hr.nn _ _) (dn _ _)) (tn u v)
      · rw [hs v j (fun e => hv ((G.sym _ _).mp e)), zero_mul, mul_zero]
        exact mul_nonneg (tn u v) (mul_nonneg (dn _ _) (wn _ _))
    · rw [mul_zero]; exact mul_nonneg (tn u v) (bn v)
  have middle i (hi : i ∈ A) u :
      (if outside A B u then L i u * act Y g u else 0) ≤
        D i u * ∑ v, tail M Y 13 u v * b v := by
    have nonneg := mul_nonneg (dn i u)
      (sum_nonneg (s := univ) fun v _ => mul_nonneg (tn u v) (bn v))
    split_ifs
    · by_cases hu : u ∈ G.nb i
      · exact mul_le_mul (hd i u) (sum_le_sum fun v _ => last i hi u hu v)
          (act_nn hy.nn gn u) (dn i u)
      · rw [hs i u hu, zero_mul]; exact nonneg
    · exact nonneg
  refine (ordinary L Z M Y A B dis sep hl hr.nn hm hy.nn hr.right hr.left hy.left eq x z hx hz).trans ?_
  have he : act Z (firstEdge L A B (act Y g)) x =
      ∑ i ∈ A, Z x i * ∑ u, if outside A B u then L i u * act Y g u else 0 := by
    unfold act firstEdge
    simp only [mul_ite, mul_zero]
    rw [← Fintype.sum_ite_mem A]
  change act Z (firstEdge L A B (act Y g)) x ≤ _
  rw [he]
  refine sum_le_sum fun i hi => mul_le_mul (hw x i) (sum_le_sum fun u _ =>
    middle i hi u) ?_ (wn x i)
  refine sum_nonneg fun u _ => ?_
  split_ifs
  · exact mul_nonneg (hl i u) (act_nn hy.nn gn u)
  · exact le_rfl

end Far48
#print axioms Far48.replacement
