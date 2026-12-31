module
public import JSCoreProfile
public import JSReserve

@[expose] public section

/-! A uniform deal in a fixed endpoint word induces the uniform labelling
of vertex stubs with the prescribed colour-pair counts. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107.Peel
open Finset SlotsBF50 OrbitBV50
set_option maxHeartbeats 1000000

variable {q n m d : ℕ} {f : Fin n → Fin q} {w : Slots m → Fin q}
    {C : Stub (Fin n) d → Label (Fin q)}

def codes (w : Slots m → Fin q) (z : Slots m) : Label (Fin q) :=
  (w z, w (EdgeBL50.mate z))

def wordFibre (d : ℕ) (f : Fin n → Fin q) (w : Slots m → Fin q) :=
  (univ : Finset (Deals (Fin n) d m)).filter fun e => f ∘ source e = w

def assignments (d : ℕ) (f : Fin n → Fin q) (w : Slots m → Fin q) :=
  (univ : Finset (Stub (Fin n) d → Label (Fin q))).filter fun C =>
    (∀ x, (C x).1 = f x.1) ∧ HistBE50.freq C = HistBE50.freq (codes w)

def assign (w : Slots m → Fin q) (e : Deals (Fin n) d m) := codes w ∘ e.symm

lemma assigned_slot {e : Deals (Fin n) d m} {C : Stub (Fin n) d → Label (Fin q)} :
    assign w e = C ↔ ∀ z, C (e z) = codes w z := by
  constructor
  · rintro rfl z
    simp [assign]
  intro h
  ext x : 1
  change codes w (e.symm x) = C x
  simpa only [Equiv.apply_symm_apply] using (h (e.symm x)).symm

lemma owner_word {e : Deals (Fin n) d m} (h : ∀ x, (C x).1 = f x.1)
    (he : assign w e = C) : f ∘ source e = w := by
  funext z
  exact (h (e z)).symm.trans (congrArg Prod.fst (assigned_slot.mp he z))

lemma assign_valid {e : Deals (Fin n) d m} (he : e ∈ wordFibre d f w) :
    assign w e ∈ assignments d f w := by
  refine mem_filter.mpr ⟨mem_univ _,?_,HistBE50.perm e.symm (codes w)⟩
  intro x
  obtain ⟨z,rfl⟩ := e.surjective x
  rw [assigned_slot.mp (show assign w e = assign w e from rfl)]
  exact (congrFun (mem_filter.mp he).2 z).symm

lemma assignment_fair :
    Fair (wordFibre d f w) (assignments d f w) (assign w) := by
  refine ⟨fun _ he => assign_valid he,?_⟩
  intro C hC D hD
  obtain ⟨u,hu⟩ := HistBE50.orbit C D ((mem_filter.mp hC).2.2.trans (mem_filter.mp hD).2.2.symm)
  refine ⟨fun e => e.trans u,?_,?_⟩
  · intro e e' h
    exact Equiv.ext (fun z => u.injective (DFunLike.congr_fun h z))
  intro e _ h
  have hh : assign w (e.trans u) = D := by
    apply assigned_slot.mpr
    intro z
    exact (congrFun hu (e z)).trans (assigned_slot.mp h z)
  exact ⟨mem_filter.mpr ⟨mem_univ _,owner_word (mem_filter.mp hD).2.1 hh⟩,hh⟩

lemma assignment_cell (hc : C ∈ assignments d f w) :
    Cell univ C ((wordFibre d f w).filter fun e => assign w e = C) := by
  refine ⟨?_,fun _ _ _ _ => mem_univ _,?_⟩
  · intro e he s
    have hu := assigned_slot.mp (mem_filter.mp he).2
    obtain ⟨z,rfl⟩ := e.surjective s
    rw [partner,Equiv.symm_apply_apply,hu,hu]
    simp [codes,EdgeBL50.back]
  intro x _ y _ h e he
  have ht : assign w (change x y e) = C := by
    apply assigned_slot.mpr
    intro z
    exact (swap_label h (e z)).trans (assigned_slot.mp (mem_filter.mp he).2 z)
  exact mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_univ _,owner_word (mem_filter.mp hc).2.1 ht⟩,ht⟩

lemma assignment_distinct (hc : C ∈ assignments d f w)
    (hw : SlotsBF50.allowed (· ≠ ·) w) (x : Stub (Fin n) d) : C x ≠ (C x).swap := by
  obtain ⟨e,he⟩ := HistBE50.orbit C (codes w) (mem_filter.mp hc).2.2
  have hh : ∀ z, codes w z ≠ (codes w z).swap := by
    rintro ⟨i,b⟩ h
    cases b
    · exact hw i (congrArg Prod.fst h)
    exact hw i (congrArg Prod.snd h)
  rw [←he]
  exact hh (e x)

lemma assignment_pool (hc : C ∈ assignments d f w) (i j : Fin q) :
    ((Peel.pool univ C (i,j)).card : ℝ) = JSCore.pool w i j := by
  have he : (Peel.pool univ C (i,j)).card = HistBE50.freq C (i,j) := by
    unfold Peel.pool HistBE50.freq
    congr 1
  rw [he,(mem_filter.mp hc).2.2,HistBE50.cast,Fintype.sum_prod_type,
    JSCore.pool,JSCore.hits,JSCore.hits,←sum_add_distrib]
  apply sum_congr rfl
  intro z _
  rw [Fintype.sum_bool,add_comm]
  simp [codes,EdgeBL50.mate,and_comm]

end PaperB.Overlap107.Peel
#print axioms PaperB.Overlap107.Peel.assignment_fair
#print axioms PaperB.Overlap107.Peel.assignment_cell
#print axioms PaperB.Overlap107.Peel.assignment_distinct
#print axioms PaperB.Overlap107.Peel.assignment_pool
