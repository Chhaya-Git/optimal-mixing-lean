module
public import Difference118
public import Spare118

@[expose] public section

/-! The signed increments have positive variance in every nonzero
direction. A constant linear statistic would have to agree along all
outgoing edges by changing a single spare letter. The three edges of
a triangle and antisymmetry force that common value to vanish. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1500000

variable {C : Type} [Fintype C] {d : ℕ} {N : C → Finset C}
  {E : C → (Fin d → C) → Prop} {μ : marked118 C d → ℝ}

/-- Assign opposite real values to the two orientations of each edge. -/
def charge119 (N : C → Finset C) (u : reps118 N → ℝ) (a b : C) :=
  ∑ e : reps118 N, ((if (a,b) = e.val then u e else 0) -
    (if (a,b) = e.val.swap then u e else 0))

theorem charge_at119 (u : reps118 N → ℝ) (e : reps118 N) :
    charge119 N u e.val.1 e.val.2 = u e := by
  have hn (f : reps118 N) : e.val ≠ f.val.swap := by
    intro he
    have he' : (e,false) = (f,true) := (label118 N).injective he
    exact Bool.false_ne_true (congrArg Prod.snd he')
  rw [charge119,sum_eq_single_of_mem e (mem_univ _)]
  · rw [ite_eq_left rfl,ite_eq_right (hn e),sub_zero]
  intro f _ hf
  have he : e.val ≠ f.val := fun h => hf (Subtype.ext h.symm)
  rw [ite_eq_right he,ite_eq_right (hn f),sub_zero]

theorem charge_flip119 (u : reps118 N → ℝ) (a b : C) :
    charge119 N u a b = -charge119 N u b a := by
  rw [charge119,charge119,←sum_neg_distrib]
  refine sum_congr rfl fun e _ => ?_
  have ha : (b,a) = e.val.swap ↔ (a,b) = e.val :=
    Prod.swap_injective.eq_iff (a:=(a,b)) (b:=e.val)
  have hb : (b,a) = e.val ↔ (a,b) = e.val.swap := by
    simpa only [Prod.swap_swap,Prod.swap_prod_mk] using
      (Prod.swap_injective.eq_iff (a:=(a,b)) (b:=e.val.swap))
  simp only [ha,hb,neg_sub]

theorem charge_sum119 (u : reps118 N → ℝ) (p : marked118 C d) :
    (∑ e, u e * (increment118 N p e : ℝ)) = ∑ i, charge119 N u p.1 (p.2 i) := by
  simp only [increment118,Int.cast_sum,mul_sum,charge119]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

theorem charge_zero119 (hs : ∀ a b, b ∈ N a ↔ a ∈ N b)
    (hc : ∀ a b, ∃ c, c ∈ N a ∧ c ∈ N b) (hsp : spare118 d N E)
    (u : reps118 N → ℝ) (b : ℝ)
    (he : ∀ a z, E a z → (∑ e, u e * (increment118 N (a,z) e : ℝ)) = b) :
    u = 0 := by
  let g := charge119 N u
  have hrow (a i j : C) (hi : i ∈ N a) (hj : j ∈ N a) : g a i = g a j := by
    obtain ⟨z,w,m,hz,hw,hiz,hjw,hrest⟩ := hsp a i j hi hj
    have h := (he a z hz).trans (he a w hw).symm
    rw [charge_sum119,charge_sum119] at h
    change (∑ n, g a (z n)) = (∑ n, g a (w n)) at h
    have ht : (∑ n ∈ univ.erase m, g a (z n)) = ∑ n ∈ univ.erase m, g a (w n) :=
      sum_congr rfl fun n hn => by rw [hrest n (mem_erase.mp hn).1]
    rw [←add_sum_erase _ _ (mem_univ m),
      ←add_sum_erase _ (fun n => g a (w n)) (mem_univ m),ht,hiz,hjw] at h
    exact add_right_cancel h
  funext e
  rw [←charge_at119 u e]
  let a := e.val.1
  let i := e.val.2
  have hi : i ∈ N a := e.property.1
  obtain ⟨c,ha,hc'⟩ := hc a i
  change charge119 N u a i = 0
  unfold g at hrow
  linarith only [hrow a i c hi ha,hrow i a c ((hs a i).mp hi) hc',
    hrow c a i ((hs a c).mp ha) ((hs i c).mp hc'),charge_flip119 u a i,
    charge_flip119 u a c,charge_flip119 u i c]

theorem positive119 (hs : ∀ a b, b ∈ N a ↔ a ∈ N b)
    (hc : ∀ a b, ∃ c, c ∈ N a ∧ c ∈ N b) (hsp : spare118 d N E)
    (hm : Law μ) (hp : ∀ a z, E a z → 0 < μ (a,z))
    (u : reps118 N → ℝ) (hu : u ≠ 0) (b : ℝ) :
    0 < ∑ p, μ p * ((∑ e, u e * (increment118 N p e : ℝ)) - b)^2 := by
  have hn (p : marked118 C d) (_ : p ∈ univ) :
      0 ≤ μ p * ((∑ e, u e * (increment118 N p e : ℝ)) - b)^2 :=
    mul_nonneg (hm.nn p) (sq_nonneg _)
  refine (sum_nonneg hn).lt_of_ne fun he => hu (charge_zero119 hs hc hsp u b ?_)
  intro a z hz
  have h := (sum_eq_zero_iff_of_nonneg hn).mp he.symm (a,z) (mem_univ _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left (hp a z hz).ne'))

end PaperB.Overlap107
#print axioms PaperB.Overlap107.charge_at119
#print axioms PaperB.Overlap107.charge_flip119
#print axioms PaperB.Overlap107.charge_sum119
#print axioms PaperB.Overlap107.charge_zero119
#print axioms PaperB.Overlap107.positive119
