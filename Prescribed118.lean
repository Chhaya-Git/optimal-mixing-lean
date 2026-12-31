module
public import Stabilizer118

@[expose] public section

/-! Prescribed letter counts on an arbitrary finite set. Slots with
label b are indexed by Fin (m b), including the empty fibres. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1500000
variable {J B : Type} [Fintype J] [Fintype B]

theorem prescribed_exists118 (m : B → ℕ) (h : ∑ b, m b = Fintype.card J) :
    ∃ f : J → B, hist115 f = m := by
  have hs : Fintype.card (Σ b, Fin (m b)) = Fintype.card J := by
    simpa only [Fintype.card_sigma,Fintype.card_fin] using h
  let e := Fintype.equivOfCardEq hs
  refine ⟨fun j => (e.symm j).1,funext fun b => ?_⟩
  rw [hist115,card_filter,←Equiv.sum_comp e,Fintype.sum_sigma]
  simp [e.symm_apply_apply,sum_const]

omit [Fintype B] in
theorem hist_table118 (f g : J → B) :
    hist115 g = hist115 f ↔ table115 g = table115 f :=
  ⟨fun he => funext fun b => Fin.ext (congrFun he b),
    fun he => funext fun b => congrArg Fin.val (congrFun he b)⟩

theorem prescribed118 (m : B → ℕ) (h : ∑ b, m b = Fintype.card J) :
    (univ.filter fun g : J → B => hist115 g = m).card * (∏ b, (m b).factorial) =
      (Fintype.card J).factorial := by
  obtain ⟨f,hf⟩ := prescribed_exists118 m h
  have he : (univ.filter fun g : J → B => hist115 g = m) =
      univ.filter fun g => table115 g = table115 f := by
    ext g
    simp only [mem_filter,mem_univ,true_and,←hf,hist_table118]
  rw [he,←hf]
  exact multinomial118 f

end PaperB.Overlap107
#print axioms PaperB.Overlap107.prescribed_exists118
#print axioms PaperB.Overlap107.hist_table118
#print axioms PaperB.Overlap107.prescribed118
