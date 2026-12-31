module
public import Whole100
public import ApplyD50

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real Rare44 Independent44 Penalty87 Clear97
set_option maxHeartbeats 1500000
variable {V C : Type*} [Fintype V] {G : Network V} {d q h m : ℕ}
    {ℓ r : ℝ} {W Y Z : Finset V} {x : V}

/-- Small threshold used to start the empirical grid. -/
def cutoff100 (ℓ : ℝ) := ⌈c₃ choiceB * ℓ⌉₊

def bad100 (G : Network V) (A : V → Finset (Option (Fin q))) (m : ℕ)
    (z : V → Option (Fin q)) : Prop :=
  (Fintype.card V:ℝ)/200 <
    mass (fun x => size G none A z x < m)

theorem component100 (hg : ready99 d G) (hn : (d:ℝ)^6*log d ≤ Fintype.card V)
    (hbig : 10^10*(1+2*choiceB) ≤ log (log d)) : component_bound d 100 G := by
  obtain ⟨⟨_,_,hr,hu,_⟩,_,_,hd,H,_⟩ := hg
  let _ : Nonempty V := Fintype.card_pos_iff.mp (Nat.cast_pos.mp H.hn)
  have hd₁ : 1 < d := by exact_mod_cast (show 1 < (d:ℝ) by linarith only [H.high,H.hl])
  exact component_of hr hu hd hd₁ hn hbig (by linarith only [hbig,choice.1])

/-- A real cutoff gives the corresponding integer cutoff exactly. -/
theorem bad100_of {A : V → Finset (Option (Fin q))} {z : V → Option (Fin q)}
    (hv : ∀ x, z x ≠ none) (hb : bad100 G A (cutoff100 ℓ) z) :
    ¬ (((active z none).filter (short G none A (c₃ choiceB * ℓ) z)).card:ℝ) ≤
      2*(Fintype.card V:ℝ)/1000 := by
  have ha : active z none = univ := by
    ext x
    exact iff_of_true (mem_active.mpr (hv x)) (mem_univ _)
  unfold bad100 at hb

  intro hu
  have hm : mass (fun x => size G none A z x < cutoff100 ℓ) ≤
      mass (short G none A (c₃ choiceB*ℓ) z) :=
    mass_mono (fun _ hx => Nat.lt_ceil.mp hx)
  rw [ha] at hu
  rw [mass_eq_card (short G none A (c₃ choiceB*ℓ) z)] at hm
  have hbad := hb.trans_le (hm.trans hu)
  linarith only [hbad,Nat.cast_nonneg (α:=ℝ) (Fintype.card V)]

end PaperB.Redraw93
#print axioms PaperB.Redraw93.component100
#print axioms PaperB.Redraw93.bad100_of
