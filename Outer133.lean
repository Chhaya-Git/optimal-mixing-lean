module
public import Symmetric133
public import Cut133

@[expose] public section

/-! Outside the logarithmic window a single unoriented coordinate
eventually exceeds any fixed energy threshold on exact return. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset Filter
set_option maxHeartbeats 1400000

variable {C : Type} [Fintype C] {d : ℕ} {N : C → Finset C}
    {F : C → C → ℝ} {D M : ℝ} {μ : marked118 C d → ℝ}

theorem Model120.outer133 (H : Model120 N F D M μ) (L : ℝ) :
    ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [Nonempty V], n₀ ≤ Fintype.card V →
      ∀ f : V → marked118 C d, rev115 f →
      ¬close117 N M (centre115 f) (words115 f) (window117 (Fintype.card V)) →
      L+1 ≤ energy133 (sym133 N M f) := by
  have hc : 0 < (d:ℝ)*M/2 := div_pos (mul_pos (Nat.cast_pos.mpr H.dp) H.mp) two_pos
  have hl : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hq : Tendsto (fun n : ℕ => (d:ℝ)*M/2 * (log (n:ℝ))^2) atTop atTop :=
    ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hl).const_mul_atTop hc
  obtain ⟨n₀,hn⟩ := eventually_atTop.mp (hq.eventually (eventually_ge_atTop (L+1)))
  refine ⟨n₀,?_⟩
  intro V _ _ hv f hr hfar
  unfold close117 at hfar
  push Not at hfar
  obtain ⟨i,j,hj,hw⟩ := hfar
  obtain ⟨⟨b,u⟩,he⟩ := label_range118 H.symm H.loop hj
  have he' : emp115 (ports115 f) (i,j) = emp115 (ports115 f) b.val := by
    rw [←he]
    cases u
    · rfl
    exact hr b.val.2 b.val.1
  have hm : shift117 M (centre115 f) (words115 f) i j =
      shift117 M (centre115 f) (words115 f) b.val.1 b.val.2 := by
    rw [ports_shift120,ports_shift120,he']
  rw [hm] at hw
  refine le_trans ?_ (single_le_sum (f := fun c => (sym133 N M f c)^2/4)
    (fun _ _ => by positivity) (mem_univ b))
  rw [sym_shift133 H.dp H.mp f hr b]
  have hh := hn (Fintype.card V) hv
  rw [←window_square117] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
    (Nat.cast_nonneg _)) hc.le)
  simpa only [sq_abs] using pow_le_pow_left₀ (window_nn117 _) hw 2

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Model120.outer133
