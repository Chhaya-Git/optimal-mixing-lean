module
public import Event142

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset Flags Flags.Secant
set_option maxHeartbeats 1600000
variable {V : Type} [Fintype V] {G : Network V} {q : ℕ}

theorem legal143 (G : Network V) (v : V) (i : Fin q) :
    let f := fun s : G.State (Fin q) => if s.val v = i then (1:ℝ) else 0
    (∑ x, ∑ s, G.uniform s * (G.draw x (fun j => plog (f j)) s - plog (G.draw x f s))) =
    ∑ s, G.uniform s * f s * log ((G.legal v s).card:ℝ) := by
  intro f
  have hz (s : G.State (Fin q)) : plog (f s) = 0 := by
    unfold f
    split <;> simp [plog]
  have hr (x : V) (s : G.State (Fin q)) : G.draw x (fun j => plog (f j)) s = 0 := by
    simp only [Network.draw,hz,sum_const_zero,zero_div]
  rw [sum_eq_single_of_mem v (mem_univ _)]
  · let g := fun s : G.State (Fin q) => log ((G.legal v s).card : ℝ)
    have hh (s : G.State (Fin q)) : -plog (G.draw v f s) = G.draw v f s * g s := by
      have h : G.draw v f s = (if i ∈ G.legal v s then (1:ℝ) else 0) /
          ((G.legal v s).card:ℝ) := by
        rw [Network.draw]
        congr 1
        rw [sum_congr rfl (g := fun a => if a = i then (1:ℝ) else 0)
          (fun a ha => by simp only [f,G.paint_at ha])]
        simp
      rw [h]
      by_cases hi : i ∈ G.legal v s <;> simp [hi,plog,g,log_inv]
    have hfix : (G.siteLaw (Fin q) 0 v).avg G.uniform g = g := by
      apply funext
      apply Update.fixed _ _ G.uniform_pos
      intro a b he
      change G.pin {v} a = G.pin {v} b at he
      simp only [g,G.outside_list he]
    have he := (G.siteLaw (Fin q) 0 v).avg_symm G.uniform f g
    rw [hfix] at he
    simp only [pair,G.avg_draw] at he
    simp only [hr,zero_sub,hh,mul_assoc]
    exact he
  intro x _ hx
  apply sum_eq_zero
  intro s _
  have h : G.draw x f s = f s := by
    rw [Network.draw]
    simp only [f,G.paint_off s _ hx.symm,sum_const,nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ (G.size_pos x s).ne'
  rw [hr,h,hz,sub_zero,mul_zero]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.legal143
