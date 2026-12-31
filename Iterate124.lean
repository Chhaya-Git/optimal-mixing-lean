module
public import Restrict124
public import Price124
public import Plant124

@[expose] public section

/-! Iterate the simplicity switch inside a family closed under a prescribed set of swaps. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open SlotsBF50 EdgeBL50 MoveBL50 HistBE50
variable {V : Type} [Fintype V] {n d q m : ℕ} {W : Finset (Slots m → V)}
    {c : V → Fin q} {g : Slots m → Fin q}

def simpleCost124 (d q : ℕ) := exp (-(2*(q:ℝ)*(2*(d+1)*d)*d))

theorem iterate124 (hn : 0 < n) (hq : 0 < q) (hm : n*d = 2*m)
    (hbig : 4*q*(2*(d+1)*d) ≤ n)
    (hw : ∀ w ∈ W, freq w = fun _ => d)
    (T : Fin m → Finset (Slots m))
    (ht : ∀ i, n ≤ 2*q*(T i).card)
    (hk : ∀ i, ∀ w ∈ W, ∀ t ∈ T i, move w i t ∈ W) :
    (W.card:ℝ)*simpleCost124 d q ≤ (W.filter (fun w => Simple w univ)).card := by
  let B := exp (-(4*(q:ℝ)*(2*(d+1)*d)/n))
  have hb : 0 < B := exp_pos _
  have hi (S : Finset (Fin m)) :
      (W.card:ℝ)*B^S.card ≤ (W.filter (fun w => Simple w S)).card := by
    induction S using Finset.induction_on with
    | empty =>
      have he : W.filter (fun w => Simple w ∅) = W := by
        ext w
        simp [Simple,Set.InjOn]
      simp [he]
    | @insert i S his ih =>
      have htp : 0 < (T i).card := Nat.pos_of_ne_zero (by
        intro h
        have h' := ht i
        rw [h,mul_zero] at h'
        omega)
      have hs := Nat.cast_le (α:=ℝ) |>.mpr (restricted124 his hw (hk i))
      rw [Nat.cast_mul,Nat.cast_mul (W.filter (fun w => Simple w (insert i S))).card] at hs
      rw [card_insert_of_notMem his,pow_succ,←mul_assoc]
      apply le_of_mul_le_mul_right _ (by positivity : 0 < ((T i).card:ℝ))
      rw [mul_assoc]
      exact (mul_le_mul ih (price124 hn hq hbig (ht i)) (by positivity) (by positivity)).trans hs
  have he := hi univ
  rw [card_univ,Fintype.card_fin,show B^m = simpleCost124 d q from power124 hn hm] at he
  exact he

end PaperB.Overlap107
#print axioms PaperB.Overlap107.iterate124
