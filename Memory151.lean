module
public import Mean151
public import Site151
public import Cheb151
public import Age151
public import Spread151

@[expose] public section

/-! A choice of reference colouring makes the expected excess matches large. Compare that start with a start having nonpositive expected excess. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Flags
variable {V : Type} [Fintype V] {G : Network V} {q k : ℕ}

theorem memory151 (hn : 1 < Fintype.card V) (hq : 2 ≤ q)
    (he : Nonempty (G.State (Fin q))) (k : ℕ) :
    ∃ x : G.State (Fin q), (Fintype.card V:ℝ)/2*(1-1/(Fintype.card V:ℝ))^k ≤
      G.heat^[k] (matches151 x) x := by
  let a := (Fintype.card V:ℝ)/2*(1-1/(Fintype.card V:ℝ))^k
  have hh := sum_le_sum (s:=univ) fun v _ => site151 hn hq he v k
  rw [sum_const,card_univ,nsmul_eq_mul,sum_comm] at hh
  simp_rw [←mul_sum,←split151] at hh
  by_contra! hab
  have ha : (∑ x : G.State (Fin q), G.uniform x * G.heat^[k] (matches151 x) x) <
      ∑ x : G.State (Fin q), G.uniform x * a :=
    sum_lt_sum_of_nonempty univ_nonempty fun x _ =>
      mul_lt_mul_of_pos_left (hab x) (G.uniform_pos x)
  rw [←sum_mul,G.uniform_sum,one_mul] at ha
  unfold a at ha
  linarith only [hh,ha]

def far151 (G : Network V) (q k : ℕ) : Prop :=
  ∃ s : G.State (Fin q), ∃ A : Finset (G.State (Fin q)),
    1/4 < |G.heat^[k] (flag139 A) s - ∑ t ∈ A, G.uniform t|

theorem memory_test151 (hn : 1 < Fintype.card V) (hq : 2 ≤ q)
    (he : Nonempty (G.State (Fin q))) {B : ℝ}
    (hb : 16*B < ((Fintype.card V:ℝ)/2*(1-1/(Fintype.card V:ℝ))^k)^2)
    (hv : ∀ f : G.State (Fin q) → ℝ, lip139 1 f →
      ∀ s, G.heat^[k] (fun z => f z^2) s - (G.heat^[k] f s)^2 ≤ B) :
    far151 G q k := by
  obtain ⟨x,hx⟩ := memory151 hn hq he k
  have hp : 0 < Fintype.card V := by omega
  have hp' : 1 < (Fintype.card V:ℝ) := by exact_mod_cast hn
  have hu : 0 < 1-1/(Fintype.card V:ℝ) :=
    sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr (by simpa using hp'))
  obtain ⟨y,hy⟩ := other151 hp x k
  exact separate151 hp (by positivity) hx hy hb (hv _ (lip_matches151 x))

theorem finite_far151 {d : ℕ} (hn : 1 < Fintype.card V) (hq : 2 ≤ q)
    (he : Nonempty (G.State (Fin q))) (hr : ∀ x, (G.nb x).card = d)
    (hk : (k:ℝ) ≤ (Fintype.card V:ℝ)*log (Fintype.card V)/(100*((d:ℝ)+2))) :
    far151 G q k := by
  have hb := age151 hn hk
  rw [mul_assoc] at hb
  exact memory_test151 hn hq he hb (fun _ hf => spread151 (by omega) hr hf k)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.memory151
#print axioms PaperB.Overlap107.memory_test151
#print axioms PaperB.Overlap107.finite_far151
