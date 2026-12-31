module
public import Condition125

@[expose] public section

/-! The cycle means and biases at the two-colour overlap scale satisfy
the summability and sign hypotheses for small-subgraph conditioning.
Only the first cycle length requires exclusion. -/
noncomputable section
namespace PaperB.Overlap107
open Real Filter

def means125 (d : ℕ) (i : ℕ) := cycleMean116 d (i+1)

def biases125 (d q : ℕ) (i : ℕ) := delta116 q (theta116 d (q-1)) (i+1)

variable {ι : Type} {l : Filter ι} {W : ι → Type} [∀ n, Fintype (W n)]
    {P X : ∀ n, W n → ℝ} {G : ∀ n, W n → Prop}
    {Y : ∀ n, W n → ℕ → ℕ} {d q : ℕ} {ℓ r : ℝ}

theorem Scale.condition125 (H : Scale d q ℓ r) (hp : ∀ᶠ n in l, Law (P n))
    (hg : ∀ᶠ n in l, ∀ w, G n w → Y n w 0 = 0)
    (hB : Tendsto (fun n => sq125 (P n) (X n)) l (nhds (full125 (means125 d) (biases125 d q))))
    (hP : ordinary125 l P Y (means125 d))
    (hQ : weighted125 l P X Y (means125 d) (biases125 d q))
    {ε : ℝ} (he : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n in l, bad125 (P n) (X n) (G n) b < ε := by
  let K := PaperB.Overlap107.inverse125 (means125 d) (biases125 d q)
  have hK : 0 < K := exp_pos _
  have hq : 1 ≤ q := by exact_mod_cast (show (1:ℝ) ≤ q by linarith only [H.many])
  have hpos (i : ℕ) (hi : i ≠ 0) : 0 < 1 + biases125 d q i :=
    H.walk_pos116 (i+1) (by omega)
  have hb : 0 < ε/(4*K) := by positivity
  refine ⟨ε/(4*K),hb,PaperB.Overlap107.condition125 hp ?_ H.square125 H.inverse125
    ?_ hB hP hQ hb ?_⟩
  · intro i
    by_cases hi : i = 0
    · subst i
      exact Or.inl (trace_loop116 hq _)
    exact Or.inr (hpos i hi)
  · filter_upwards [hg] with n hn
    intro w hw i
    by_cases hi : i = 0
    · subst i
      exact Or.inl (hn w hw)
    exact Or.inr (hpos i hi)
  change 2*(ε/(4*K))*K < ε
  rw [show 2*(ε/(4*K))*K = ε/2 by field_simp; norm_num]
  exact half_lt_self he

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.condition125
