module
public import Lower151

@[expose] public section

/-! Matching order in n and the requested error probability at fixed degree. Time is the least number of single-site updates ensuring the bound for every start and event. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Flags
variable {V : Type} [Fintype V] {G : Network V} {q k : ℕ}
variable {d : ℕ} {η : ℝ}

def tv151 (G : Network V) (q : ℕ) (η : ℝ) (k : ℕ) : Prop :=
  ∀ (x : G.State (Fin q)) (A : Finset (G.State (Fin q))),
    |G.heat^[k] (flag139 A) x - ∑ t ∈ A, G.uniform t| ≤ η

open scoped PaperB.ComparedNumerals in
def cost151 (n d : ℕ) : ℝ :=
  (n:ℝ) * (log n + log ((d:ℝ)-1) - log 32 - 1/16)/(2*(d:ℝ))

open scoped PaperB.ComparedNumerals in
def optimum151 (G : Network V) (d q : ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → η ≤ 1/4 → ∃ k : ℕ,
    IsLeast {j | tv151 G q η j} k ∧
    cost151 (Fintype.card V) d < k ∧
    (Fintype.card V:ℝ)*(log (Fintype.card V)-log (32*log (Fintype.card V))-2) /
      (2*((increase151 d q:ℝ)+1)) < k ∧
    ((Fintype.card V:ℝ)-1)*log (1/((q:ℝ)/(q-1)*η)) ≤ k ∧
    k ≤ ⌈tvTime139 d (Fintype.card V) η⌉₊

theorem enough151 (hη : η ≤ 1/4) (ht : tv151 G q η k) : ¬far151 G q k := by
  rintro ⟨s,A,h⟩
  exact h.not_ge ((ht s A).trans hη)

theorem timing151 (hn : 1 < Fintype.card V) (hr : ∀ x, (G.nb x).card = d)
    (hd : 2 ≤ d) (hq : 2 ≤ q) (hm : mixes139 G d q) : optimum151 G d q := by
  intro η he hu
  have hb : tv151 G q η ⌈tvTime139 d (Fintype.card V) η⌉₊ :=
    hm.2.2 η he (by linarith only [hu]) _ (Nat.le_ceil _)
  have hex : ∃ k : ℕ, tv151 G q η k := ⟨_,hb⟩
  have h := Nat.find_spec hex
  refine ⟨Nat.find hex,⟨h,fun _ hv => Nat.find_min' hex hv⟩,?_,?_,
    error_sharp151 hn hq hm.1 h,Nat.find_min' hex hb⟩
  · exact lt_of_not_ge fun hk => enough151 hu h (lower151 hn hr hd hq hm.1 hk)
  exact lt_of_not_ge fun hk => enough151 hu h (speed151 hn hr hq hm.1 hk)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.enough151
#print axioms PaperB.Overlap107.timing151
