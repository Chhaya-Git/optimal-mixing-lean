module
public import Factor118

@[expose] public section

/-! In a reversible decoration both orientations occur equally often,
and labels outside the compatibility graph do not contribute. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1500000
variable {C V J : Type} [Fintype C] [Fintype V] [Fintype J] [Nonempty V]
  {d : ℕ} {N : C → Finset C}

theorem hist_symm120 (hd : 0 < d) (f : V → C × (Fin d → C)) (hr : rev115 f)
    (b : reps118 N) :
    hist115 (ports115 f) (label118 N (b,true)) =
      hist115 (ports115 f) (label118 N (b,false)) := by
  have : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have hx := hr b.val.2 b.val.1
  unfold emp115 at hx
  have he := (div_left_inj' (by positivity : (Fintype.card (V × Fin d):ℝ) ≠ 0)).mp hx
  exact Nat.cast_injective (R:=ℝ) he

theorem mult120 (e : J × Bool ≃ V × Fin d) (hd : 0 < d)
    (hs : ∀ i j, j ∈ N i ↔ i ∈ N j) (hn : ∀ i, i ∉ N i)
    (f : V → C × (Fin d → C)) (hv : ∀ v i, (f v).2 i ∈ N (f v).1) (hr : rev115 f) :
    (∑ b : reps118 N, hist115 (ports115 f) b.val) = Fintype.card J :=
  half118 e (label118 N) (ports115 f)
    (fun v => label_range118 hs hn (hv v.1 v.2)) (hist_symm120 hd f hr)

omit [Fintype J] in
theorem sum_pair120 (_e : J × Bool ≃ V × Fin d) (hd : 0 < d)
    (hs : ∀ i j, j ∈ N i ↔ i ∈ N j) (hn : ∀ i, i ∉ N i)
    (f : V → C × (Fin d → C)) (hv : ∀ v i, (f v).2 i ∈ N (f v).1) (hr : rev115 f)
    (g : ℕ → ℝ) (hg : g 0 = 0) :
    (∑ a : C × C, g (hist115 (ports115 f) a)) =
      2 * ∑ b : reps118 N, g (hist115 (ports115 f) b.val) := by
  have he (v : V × Fin d) : ports115 f v ∈ Set.range (label118 N) :=
    label_range118 hs hn (hv _ _)
  have h0 (a : C × C) (_ : a ∈ univ) (ha : a ∉ univ.map (label118 N)) :
      g (hist115 (ports115 f) a) = 0 := by
    rw [outside118 (label118 N) (ports115 f) he
      (fun ⟨b,hb⟩ => ha (mem_map.mpr ⟨b,mem_univ _,hb⟩)),hg]
  rw [←sum_subset (subset_univ (univ.map (label118 N))) h0,sum_map,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,hist_symm120 hd f hr,sum_add_distrib,two_mul]
  rfl

end PaperB.Overlap107
#print axioms PaperB.Overlap107.hist_symm120
#print axioms PaperB.Overlap107.mult120
#print axioms PaperB.Overlap107.sum_pair120
