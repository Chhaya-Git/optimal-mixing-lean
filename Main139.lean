module
public import Heat139
public import Greedy139

@[expose] public section

/-! For every nonempty d-regular graph and every q>2d, connectivity and the claimed total variation estimate. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {V C : Type} [Fintype V] [Fintype C] {G : Network V} {d : ℕ}

theorem distance139 (hr : ∀ x, (G.nb x).card = d)
    (hn : 0 < Fintype.card V) (hd : 2*d < Fintype.card C)
    (k : ℕ) (s : G.State C) (A : Finset (G.State C)) :
    |G.heat^[k] (flag139 A) s - ∑ t ∈ A, G.uniform t| ≤ error139 d (Fintype.card V) k := by
  apply tv139 hn
  intro t
  rw [←exp_pow139]
  exact (iter139 hr hn hd A k s t).trans
    (mul_le_mul_of_nonneg_left (ham_le139 s t) (pow_nonneg (exp_pos _).le _))

theorem large139 (hr : ∀ x, (G.nb x).card = d)
    (hn : 0 < Fintype.card V) (hd : 2*d < Fintype.card C) :
    Nonempty (G.State C) ∧
    (∀ s t : G.State C, Relation.ReflTransGen (G.move univ) s t) ∧
    ∀ (k : ℕ) (s : G.State C) (A : Finset (G.State C)),
      |G.heat^[k] (flag139 A) s - ∑ t ∈ A, G.uniform t| ≤
        Fintype.card V * exp (-(k:ℝ)/(((d:ℝ)+1)*Fintype.card V)) := by
  refine ⟨greedy139 hr (by omega),connected139 ?_,distance139 hr hn hd⟩
  intro s A
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (vanishes139 d hn) (fun _ => abs_nonneg _) (fun k => distance139 hr hn hd k s A)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.distance139
#print axioms PaperB.Overlap107.large139
