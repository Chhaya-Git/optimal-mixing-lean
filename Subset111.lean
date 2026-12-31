module
public import Require111
public import Second111
public import Support111

@[expose] public section

/-! Row and column coverage on arbitrary sets remains exchangeable. On
the interpolation path it dominates the full event, so every logarithm
at a positive source is defined, even at both endpoints. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1600000
variable {q d : ℕ} {t : Cell q → ℝ} {a : Cell q} {I J : Finset (Fin q)}

theorem needs_positions111 (I : Finset (Fin q)) (w : Fin d → Fin q) (σ : Equiv.Perm (Fin d)) :
    needs111 I (w ∘ σ) ↔ needs111 I w := by
  constructor
  · intro h i hi
    obtain ⟨k,hk⟩ := h i hi
    exact ⟨σ k,hk⟩
  · intro h i hi
    obtain ⟨k,hk⟩ := h i hi
    obtain ⟨k',rfl⟩ := σ.surjective k
    exact ⟨k',hk⟩

theorem cover_positions111 (I J : Finset (Fin q)) (z : Fin d → Cell q)
    (σ : Equiv.Perm (Fin d)) : cover111 I J (z ∘ σ) ↔ cover111 I J z :=
  and_congr (needs_positions111 I (fun k => (z k).1) σ)
    (needs_positions111 J (fun k => (z k).2) σ)

theorem valid_cover111 (hI : I ⊆ univ.erase a.1) (hJ : J ⊆ univ.erase a.2)
    {z : Fin d → Cell q} (hz : valid a z) : cover111 I J z :=
  ⟨fun i hi => hz.2.1 i (mem_erase.mp (hI hi)).1,
    fun j hj => hz.2.2 j (mem_erase.mp (hJ hj)).1⟩

theorem valid_le_cover111 (ht : Law t)
    (hI : I ⊆ univ.erase a.1) (hJ : J ⊆ univ.erase a.2) :
    chance (d:=d) (valid a) t ≤ chance (d:=d) (cover111 I J) t :=
  chance_mono ht fun _ hz => valid_cover111 hI hJ hz

theorem cover_endpoint111 (ht : Law t)
    (hI : I ⊆ univ.erase a.1) (hJ : J ⊆ univ.erase a.2) :
    chance (d:=d) (valid a) t ≤ chance (d:=d) (cover111 I J) (mix111 t 1) := by
  rw [mix111_one]
  exact valid_le_cover111 ht hI hJ

theorem Profile.cover_path_pos111 {x : Fin q → Fin q → ℝ} {P : Cell q → (Fin d → Cell q) → ℝ}
    (D : Profile x P) (ha : 0 < cell x a)
    (hI : I ⊆ univ.erase a.1) (hJ : J ⊆ univ.erase a.2)
    {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    0 < chance (d:=d) (cover111 I J) (mix111 (tilted x P a) u) := by
  have ht : Law (tilted x P a) := tilt_law (freq_law (D.law a ha) D.len) (D.positive_ref ha)
  exact (D.path_pos111 ha hu).trans_le (valid_le_cover111 (mix_law111 ht hu) hI hJ)

theorem delete_cover111 (I J : Finset (Fin q)) (t : Cell q → ℝ) (u : ℝ) :
    marked111 (d:=d+1) (cover111 I J) t u = ((d:ℝ)+1) * ∑ b, change111 t b *
      chance (d:=d) (fun z => cover111 I J (Fin.cons b z)) (mix111 t u) :=
  delete_exchangeable111 (cover111 I J) (cover_positions111 I J) t u

theorem first_cover111 (I J : Finset (Fin q)) (t : Cell q → ℝ) (u : ℝ) :
    HasDerivAt (fun v => chance (d:=d+1) (cover111 I J) (mix111 t v))
      (((d:ℝ)+1) * ∑ b, change111 t b *
        chance (d:=d) (fun z => cover111 I J (Fin.cons b z)) (mix111 t u)) u := by
  rw [←delete_cover111]
  exact marked_deriv111 _ _ _

theorem second_cover111 (I J : Finset (Fin q)) (t : Cell q → ℝ) (u : ℝ) :
    HasDerivAt (fun v => marked111 (d:=d+2) (cover111 I J) t v)
      (((d:ℝ)+2)*((d:ℝ)+1) * ∑ b, ∑ c, change111 t b * change111 t c *
        chance (d:=d) (fun z => cover111 I J (Fin.cons b (Fin.cons c z))) (mix111 t u)) u :=
  second_exchangeable111 (cover111 I J) (cover_positions111 I J) t u

end PaperB.Overlap107
#print axioms PaperB.Overlap107.cover_positions111
#print axioms PaperB.Overlap107.valid_cover111
#print axioms PaperB.Overlap107.valid_le_cover111
#print axioms PaperB.Overlap107.cover_endpoint111
#print axioms PaperB.Overlap107.Profile.cover_path_pos111
#print axioms PaperB.Overlap107.delete_cover111
#print axioms PaperB.Overlap107.first_cover111
#print axioms PaperB.Overlap107.second_cover111
