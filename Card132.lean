module
public import Main131

@[expose] public section

/-! There are M/2 unoriented types. The mean multiplicity on exact return is nd/M. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C V J : Type} [Fintype C] [Fintype V] [Fintype J]
  {d : ℕ} {N : C → Finset C} {F : C → C → ℝ} {D M : ℝ}
  {μ : marked118 C d → ℝ}

theorem Model120.card132 (H : Model120 N F D M μ) :
    2*(Fintype.card (reps118 N):ℝ) = M := by
  have ha (x : reps118 N × Bool) : (label118 N x).2 ∈ N (label118 N x).1 := by
    obtain ⟨b,u⟩ := x
    cases u
    · exact b.property.1
    exact (H.symm _ _).mp b.property.1
  let g : (reps118 N × Bool) → (Σ a : C, ↥(N a)) :=
    fun x => ⟨(label118 N x).1,⟨(label118 N x).2,ha x⟩⟩
  have hi : Function.Injective g := by
    intro x y h
    exact (label118 N).injective (congrArg (fun z : Σ a : C, ↥(N a) => (z.1,z.2.val)) h)
  have hs : Function.Surjective g := by
    rintro ⟨a,⟨b,hb⟩⟩
    obtain ⟨x,hx⟩ := label_range118 H.symm H.loop hb
    refine ⟨x,?_⟩
    have he (z : C × C) (hz : z.2 ∈ N z.1) (h : z = (a,b)) :
        (⟨z.1,⟨z.2,hz⟩⟩ : Σ i, ↥(N i)) = ⟨a,⟨b,hb⟩⟩ := by subst z; rfl
    exact he _ (ha x) hx
  have he := Fintype.card_congr (Equiv.ofBijective g ⟨hi,hs⟩)
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_sigma,mul_comm] at he
  have h := congrArg (Nat.cast : ℕ → ℝ) he
  simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum,Fintype.card_coe,H.card,sum_const,
    card_univ,nsmul_eq_mul,← H.size] using h

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Model120.card132
