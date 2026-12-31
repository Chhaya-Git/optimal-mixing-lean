module
public import Average139
public import Hamming139

@[expose] public section

/-! A dual estimate for the two legal-list averages at one update site. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {V C : Type} [Fintype V] [Fintype C] {G : Network V} {d : ℕ}

def lip139 (L : ℝ) (f : G.State C → ℝ) :=
  ∀ s t, |f s - f t| ≤ L * ham139 s t

theorem draw139 (hr : ∀ x, (G.nb x).card = d) (hd : 2*d < Fintype.card C)
    {L : ℝ} (hL : 0 ≤ L) {f : G.State C → ℝ} (hf : lip139 L f)
    (s t : G.State C) (x : V) :
    |G.draw x f s - G.draw x f t| ≤
      L * (ham139 s t - miss139 s t x) + L * (diff139 s t x / ((Fintype.card C:ℝ)-d)) := by
  have hm : 0 < (Fintype.card C:ℝ)-d := sub_pos.mpr (by exact_mod_cast
    (show d < Fintype.card C by omega))
  exact average139 (G.legal x s) (G.legal x t)
    (fun a => f (G.paint x s a)) (fun a => f (G.paint x t a)) hL hm
    (legal_size139 hr s x) (legal_size139 hr t x) (legal_diff139 s t x)
    ((legal_diff139 t s x).trans_eq (diff_symm139 t s x))
    (fun a ha hb => by
      have hh := hf (G.paint x s a) (G.paint x t a)
      rw [ham_paint139 ha hb,ite_eq_left rfl,add_zero] at hh
      exact hh)
    (fun a ha b hb => by
      refine (hf _ _).trans ?_
      rw [ham_paint139 ha hb,mul_add]
      exact add_le_add le_rfl (mul_le_of_le_one_right hL (by split <;> norm_num)))

end PaperB.Overlap107
#print axioms PaperB.Overlap107.draw139
