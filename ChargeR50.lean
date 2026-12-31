module
public import OuterR50

@[expose] public section

/-! The total exterior charge is bounded by the exterior
degree times the threshold-dependent factor. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 PlanE50
open EdgesT50 ExposeT50 MissT50 HolesT50
namespace ChargeR50
set_option maxHeartbeats 1500000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
  {T W : Finset V} {m M q : ℕ} {u p r z d H A R : ℝ} {v y : V} {s t : Sample V}

open OuterR50
variable {P : Plan G C}

lemma nonneg (hm : 2 ≤ m) (P : Plan G C) (v : V) (i : C) :
    0 ≤ alpha P (frozen P m) v i := by
  refine sum_nonneg fun y hy => ?_
  have hh := (size hm (mem_sdiff.mp hy).2).2
  unfold charge
  exact ite_nonneg (div_nonneg zero_le_one (by linarith)) le_rfl

lemma total (hm : 2 ≤ m) (P : Plan G C) (v : V) :
    ∑ i, alpha P (frozen P m) v i ≤
      (m:ℝ)/(m-1) * (G.nb v \ frozen P m).card := by
  unfold alpha
  rw [sum_comm]
  exact (sum_le_sum fun _ h => OuterR50.total hm (mem_sdiff.mp h).2).trans_eq
    (by rw [sum_const,nsmul_eq_mul,mul_comm])

omit [Fintype C] in
lemma neighbors (he : same T s t) (hy : y ∉ T) (v : V) :
    v ∈ (graph s).nb y ↔ v ∈ (graph t).nb y := by
  have hh : key y v ∉ keys T := fun h => hy (EdgesT50.mem.mp h).1
  rw [edge,edge,he _ hh]

lemma constant {P : Plan (graph s) C} {Q : Plan (graph t) C}
    (he : same T s t) (hc : P.state.val = Q.state.val)
    (hx : P.extra = Q.extra) (hb : P.ban = Q.ban) :
    alpha P T = alpha Q T := by
  funext v i
  have hv : (graph s).nb v \ T = (graph t).nb v \ T := by
    ext y
    by_cases hy : y ∈ T
    · simp [hy]
    rw [mem_sdiff,mem_sdiff,(graph s).sym v y,(graph t).sym v y,neighbors he hy]
  unfold alpha
  rw [hv]
  refine sum_congr rfl fun y hy => ?_
  have hn : P.names y = Q.names y := by
    ext j
    simp only [Plan.names_iff,neighbors he (mem_sdiff.mp hy).2,hc,hx,hb]
  rw [charge,charge,hn]

end ChargeR50
#print axioms ChargeR50.total
#print axioms ChargeR50.constant
