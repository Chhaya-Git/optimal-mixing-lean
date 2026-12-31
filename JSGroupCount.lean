module
public import JSGroupLaw
public import JSTailClass

@[expose] public section

/-! Identify the exact observed pool sizes with the statistics tested on
one row of marked labels. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107.Peel
open Finset SlotsBF50 Real
set_option maxHeartbeats 1500000

variable {q n m d : ℕ} {f : Fin n → Fin q} {w : Slots m → Fin q}
    {C : Stub (Fin n) d → Label (Fin q)}

lemma sum_row (hc : C ∈ assignments d f w) (E : Stub (Fin n) d → Prop) [DecidablePred E]
    (i j : Fin q) :
    (((pool univ C (i,j)).filter E).card : ℝ) =
      ∑ v : Row f i, ∑ b : Fin d,
        if (C (v.val,b)).2 = j ∧ E (v.val,b) then (1:ℝ) else 0 := by
  let F := fun x : Fin n => ∑ b : Fin d, if (C (x,b)).2 = j ∧ E (x,b) then (1:ℝ) else 0
  refine Eq.trans ?_ (sum_subtype (p:=fun x => f x = i) (univ.filter fun x => f x = i) (by simp) F)
  rw [pool,filter_filter,←sum_boole,Fintype.sum_prod_type,sum_filter]
  apply sum_congr rfl
  intro x _
  have eq (b : Fin d) : C (x,b) = (i,j) ↔ f x = i ∧ (C (x,b)).2 = j := by
    rw [Prod.ext_iff,(mem_filter.mp hc).2.1]
  by_cases he : f x = i <;> simp [eq,he,F]

lemma weak_row (f : Fin n → Fin q) (g : Stub (Fin n) d → Bool)
    (i : Fin q) (v : Row f i) :
    weakBits f C g v.val ↔ JSTail.vulnerable i (rowWord f i C g v) := by
  rw [weakBits,v.property,JSTail.vulnerable]
  constructor
  · rintro ⟨j,hj,hh⟩
    refine ⟨j,hj,fun b hb => ?_⟩
    have he := hh (v.val,b) rfl (congrArg Prod.fst hb)
    exact (by decide : true ≠ false) (he.symm.trans (congrArg Prod.snd hb))
  rintro ⟨j,hj,hh⟩
  refine ⟨j,hj,?_⟩
  rintro ⟨x,b⟩ hx h
  change x = v.val at hx
  subst x
  cases he : g (v.val,b) with
  | false => exact (hh b (Prod.ext h he)).elim
  | true => rfl

lemma early_row (hc : C ∈ assignments d f w) (g : Stub (Fin n) d → Bool) (i j : Fin q) :
    ((earlyBits C g (i,j)).card : ℝ) =
      ∑ v, JSTail.early j (rowWord f i C g v) := by
  rw [earlyBits,sum_row hc]
  apply sum_congr rfl
  intro v _
  rw [JSTail.early,JSTail.count_sum]
  apply sum_congr rfl
  intro b _
  by_cases hl : (C (v.val,b)).2 = j <;> by_cases hm : g (v.val,b) = true <;> simp [rowWord,hl,hm]

lemma affected_row (hc : C ∈ assignments d f w) (g : Stub (Fin n) d → Bool) (i j : Fin q) :
    ((affected f C g (i,j)).card : ℝ) =
      ∑ v, JSTail.risk i j (rowWord f i C g v) := by
  rw [affected,sum_row hc]
  apply sum_congr rfl
  intro v _
  rw [JSTail.risk,JSTail.load,JSTail.count_sum]
  by_cases hh : JSTail.vulnerable i (rowWord f i C g v)
  · rw [ite_eq_left hh]
    have hx := (weak_row _ _ _ _).mpr hh
    apply sum_congr rfl
    intro b _
    by_cases hl : (C (v.val,b)).2 = j <;> simp [hx,JSTail.target,rowWord,hl]
  have hx := mt (weak_row _ _ _ _).mp hh
  simp [hx,hh]

theorem bad_row (hd : 0 < d) (hz : coreZone150 d q) (hn : 0 < n)
    (hb : JSCore.balanced (JSCore.fraction d q) (JSCore.classes f))
    (hc : C ∈ assignments d f w) {g : Stub (Fin n) d → Bool} (hh : unsafeBits f C g) :
    ∃ i j, j ≠ i ∧ JSTail.classBad d i j (JSCore.fraction d q)
      (rowLaw d f w i) (rowWord f i C g) := by
  obtain ⟨⟨i,j⟩,he⟩ := unsafe_split hc hh
  refine ⟨i,j,?_,?_⟩
  · intro hj
    subst j
    exact he.elim (fun h => h.1 rfl) (fun h => h.1 rfl)
  rw [JSTail.classBad,row_identity hd (row_pos hd hz hn hb i),←assignment_pool hc,←early_row hc,
    ← affected_row hc]
  exact he.imp And.right And.right

end PaperB.Overlap107.Peel
#print axioms PaperB.Overlap107.Peel.bad_row
