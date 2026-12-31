module
public import Closed129

@[expose] public section

/-! A closed port set that contains all the ports at each vertex it visits must contain every tour it meets. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open scoped Fin.CommRing
variable {V : Type} {d j : ℕ} {p : V × Fin d → V × Fin d} {x : tour127 V d j}

theorem walk129 (hp : Function.Involutive p) (hx : runs127 p x)
    {s : Finset (V × Fin d)} (hc : ∀ z ∈ s, p z ∈ s)
    (hf : ∀ z ∈ s, ∀ w ∈ support127 x, w.1 = z.1 → w ∈ s)
    {z : V × Fin d} (hz : z ∈ s) (ht : z ∈ support127 x) :
    support127 x ⊆ s := by
  obtain ⟨y,hy,he,h0⟩ := rotate127 hp hx ht
  rw [←he] at hf ⊢
  have hi (i : Fin (j+1)) (b : Bool) : port127 y i b ∈ s := by
    induction i using Fin.induction generalizing b with
    | zero =>
      rw [←h0] at hz
      exact hf _ hz _ (port_mem127 y 0 b) rfl
    | succ i ih =>
      have h := hc _ (ih true)
      have hk : i.castSucc + 1 = i.succ := by rw [Fin.coeSucc_eq_succ]
      rw [hy.2,hk] at h
      exact hf _ h _ (port_mem127 y i.succ b) rfl
  intro w hw
  obtain ⟨⟨i,b⟩,_,rfl⟩ := mem_image.mp hw
  exact hi i b

end PaperB.Overlap107
#print axioms PaperB.Overlap107.walk129
