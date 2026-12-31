module
public import Average86
public import Order86
public import Perm86
public import Uniform86
public import Tangent84

@[expose] public section
noncomputable section
namespace PaperB.Draw84
open Finset Real
variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

/-- Replace one draw at a time by a uniform draw with the same blank probability.
Waiving the requirement to see a rare label is more helpful. -/
theorem equal_best {z : ℝ} (p : α → ℝ) (hp : ∀ i, 0 ≤ p i)
    (he : ∑ i, p i = z) (hz : z ≤ 1) (d : ℕ) :
    mixed z (List.replicate d p) univ ≤ P d (Fintype.card α) z := by
  let x := z / (Fintype.card α : ℝ)
  let u : α → ℝ := fun _ => x
  have hn : 0 < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  have hz0 : 0 ≤ z := he ▸ sum_nonneg (fun i _ => hp i)
  have hx : 0 ≤ x := div_nonneg hz0 hn.le
  have hu : (Fintype.card α : ℝ) * x = z := by unfold x; field_simp
  have claim (m n : ℕ) :
      mixed z (List.replicate m p ++ List.replicate n u) univ ≤
        P (m+n) (Fintype.card α) z := by
    induction m generalizing n with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, zero_add]
      exact le_of_eq (by rw [show u = fun _ : α => x from rfl,
        mixed_uniform z x hu, card_univ]; rfl)
    | succ m ih =>
      let ws := List.replicate m p ++ List.replicate n u
      have mem (w) (hw : w ∈ ws) : w = p ∨ w = u := by
        rcases List.mem_append.mp hw with h | h
        · exact Or.inl (List.mem_replicate.mp h).2
        · exact Or.inr (List.mem_replicate.mp h).2
      have hw : ∀ w ∈ ws, ∀ i, 0 ≤ w i := by
        intro w h i
        rcases mem w h with e | e
        · rw [e]; exact hp i
        · rw [e]; exact hx
      have hcov := cover_cov p (fun i => mixed z ws (univ.erase i)) (hu.trans he.symm)
        (by
          intro i j hij
          refine mixed_order hz ws hw univ i j (mem_univ _) (mem_univ _) ?_
          intro w h
          rcases mem w h with e | e
          · rw [e]; exact hij
          · rw [e])
      have hperm : (u :: ws).Perm (List.replicate m p ++ List.replicate (n+1) u) := by
        rw [List.replicate_succ]
        exact List.perm_middle.symm
      rw [List.replicate_succ, List.cons_append]
      calc
        mixed z (p :: ws) univ ≤ mixed z (u :: ws) univ := by
          rw [mixed, mixed]
          exact add_le_add le_rfl hcov
        _ = mixed z (List.replicate m p ++ List.replicate (n+1) u) univ :=
          mixed_perm z hperm _
        _ ≤ _ := by rw [show m+1+n=m+(n+1) by omega]; exact ih (n+1)
  simpa using claim d 0

/-- The exact log tangent holds for arbitrary name probabilities of total mass z.
At zero coverage use the unlogged bound above, since Lean defines log 0 = 0. -/
theorem unequal_tangent {z : ℝ} (p : α → ℝ) (hp : ∀ i, 0 ≤ p i)
    (he : ∑ i, p i = z) (hz0 : 0 < z) (hz : z ≤ 1) {d Q : ℕ}
    (hkQ : Fintype.card α ≤ Q) (hQ : 2 ≤ Q) (hd : Fintype.card α ≤ d)
    (hpos : 0 < mixed z (List.replicate d p) univ) :
    let k := Fintype.card α
    let x := 1/(Q:ℝ)
    let b := (d:ℝ)*(1-x)^(d-1) * cover (1/((Q:ℝ)-1)) (d-1) (k-1) / cover x d k
    log (mixed z (List.replicate d p) univ) ≤ log (cover x d k) + b * (z-(k:ℝ)/Q) := by
  have h := exact_tangent Fintype.card_pos hkQ hQ hd hz0 hz
  exact (log_le_log hpos (equal_best p hp he hz d)).trans h.2.2.2

end PaperB.Draw84
#print axioms PaperB.Draw84.equal_best
#print axioms PaperB.Draw84.unequal_tangent
