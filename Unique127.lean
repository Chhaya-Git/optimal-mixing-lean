module
public import Tour127

@[expose] public section

/-! A running tour on a fixed support is determined by its initial
outgoing port. At every vertex the two ports are distinct, so arrival
at a specified port determines the departure port. -/
noncomputable section
open scoped Classical Fin.CommRing
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1500000
variable {V : Type} {d j : ℕ} {p : V × Fin d → V × Fin d} {x y : tour127 V d j}

theorem same_site127 (hx : good127 x) (hy : good127 y)
    (hs : support127 x = support127 y) {i k : Fin (j+1)} {b : Bool}
    (hp : port127 x i b = port127 y k b) : x i = y k := by
  have hf : (x i).1 = (y k).1 := congrArg (fun z : V × Fin d => z.1) hp
  have hg : (x i).2 b = (y k).2 b := congrArg Prod.snd hp
  refine Prod.ext hf (funext fun c => ?_)
  by_cases hc : c = b
  · exact hc.symm ▸ hg
  have hmem : port127 x i c ∈ support127 y := hs ▸ port_mem127 x i c
  obtain ⟨⟨l,a⟩,_,he⟩ := mem_image.mp hmem
  have hl : l = k := hy.1 ((congrArg Prod.fst he).trans hf)
  subst l
  have ha : (y k).2 a = (x i).2 c := congrArg Prod.snd he
  have hne : a ≠ b := by
    rintro rfl
    have heq := hg.trans ha
    cases c <;> cases a <;> first | exact (hc rfl).elim | exact hx.2 i heq | exact hx.2 i heq.symm
  have hac : a = c := by cases a <;> cases b <;> cases c <;> simp_all
  rw [hac] at ha
  exact ha.symm

theorem unique127 (hx : runs127 p x) (hy : runs127 p y)
    (hs : support127 x = support127 y)
    (hp : port127 x 0 true = port127 y 0 true) : x = y := by
  funext i
  induction i using Fin.induction with
  | zero => exact same_site127 hx.1 hy.1 hs hp
  | succ i ih =>
    have he : port127 x i.castSucc true = port127 y i.castSucc true := by
      rw [port127,port127,ih]
    have hstep := (hx.2 i.castSucc).symm.trans ((congrArg p he).trans (hy.2 i.castSucc))
    have hk : i.castSucc + 1 = i.succ := by
      rw [Fin.coeSucc_eq_succ]
    rw [hk] at hstep
    exact same_site127 hx.1 hy.1 hs hstep

end PaperB.Overlap107
#print axioms PaperB.Overlap107.same_site127
#print axioms PaperB.Overlap107.unique127
