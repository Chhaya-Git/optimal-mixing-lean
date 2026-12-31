module
public import JSGroupRows

@[expose] public section

/-! Conditional on the endpoint word, every assignment of the target
colours in one class with the right histogram is equally likely. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107.Peel
open Finset SlotsBF50 Real Filter
set_option maxHeartbeats 1450000

variable {q n m d : ℕ} {f : Fin n → Fin q} {w : Slots m → Fin q}
    {C : Stub (Fin n) d → Label (Fin q)} {i : Fin q}

def rowEmbed (f : Fin n → Fin q) (i : Fin q) (d : ℕ) :
    Stub (Row f i) d ≃ {s : Stub (Fin n) d // f s.1 = i} where
  toFun x := ⟨(x.1.val,x.2),x.1.property⟩
  invFun x := (⟨x.val.1,x.property⟩,x.val.2)
  left_inv _ := rfl
  right_inv _ := rfl

def incl (f : Fin n → Fin q) (i : Fin q) (d : ℕ) :
    Stub (Row f i) d ↪ Stub (Fin n) d where
  toFun x := (x.1.val,x.2)
  inj' _ _ he := (rowEmbed f i d).injective (Subtype.ext he)

def readRow (f : Fin n → Fin q) (i : Fin q) (C : Stub (Fin n) d → Label (Fin q)) :
    Stub (Row f i) d → Fin q := fun x => (C (incl f i d x)).2

def profileRow (w : Slots m → Fin q) (i j : Fin q) : ℕ :=
  HistBE50.freq (codes w) (i,j)

theorem freq_row (hc : C ∈ assignments d f w) (i : Fin q) :
    HistBE50.freq (readRow f i C) = profileRow w i := by
  funext j
  unfold profileRow
  rw [←(mem_filter.mp hc).2.2]
  change (pool univ (readRow f i C) j).card = (pool univ C (i,j)).card
  refine card_bij (fun x _ => incl f i d x) ?_ ?_ ?_
  · intro x hx
    exact in_pool.mpr ⟨mem_univ _,Prod.ext
      (((mem_filter.mp hc).2.1 _).trans x.1.property) (in_pool.mp hx).2⟩
  · exact fun _ _ _ _ h => (incl f i d).injective h
  intro x hx
  have hei : f x.1 = i := ((mem_filter.mp hc).2.1 _).symm.trans
    (congrArg Prod.fst (in_pool.mp hx).2)
  exact ⟨(⟨x.1,hei⟩,x.2),in_pool.mpr
    ⟨mem_univ _,congrArg Prod.snd (in_pool.mp hx).2⟩,rfl⟩

theorem exchange (σ : Equiv.Perm (Stub (Row f i) d)) (s : Stub (Fin n) d) :
    f ((σ.extendDomain (rowEmbed f i d)) s).1 = f s.1 := by
  by_cases hs : f s.1 = i
  · rw [Equiv.Perm.extendDomain_apply_subtype σ (rowEmbed f i d) (b:=s) hs,hs]
    exact (rowEmbed f i d _).property
  rw [Equiv.Perm.extendDomain_apply_not_subtype σ (rowEmbed f i d) (b:=s) hs]

theorem uniform_row (d : ℕ) (f : Fin n → Fin q) (w : Slots m → Fin q) (i : Fin q) :
    Fair (assignments d f w) (HistBE50.slice (Stub (Row f i) d) (profileRow w i))
      (readRow f i) := by
  refine ⟨fun _ hc => HistBE50.mem.mpr (freq_row hc i),?_⟩
  intro x hx y hy
  obtain ⟨u,hu⟩ := HistBE50.orbit y x
    ((HistBE50.mem.mp hy).trans (HistBE50.mem.mp hx).symm)
  let τ := Equiv.Perm.extendDomain u (rowEmbed f i d)
  refine ⟨fun C => C ∘ τ,?_,?_⟩
  · intro c c' he
    funext s
    obtain ⟨s,rfl⟩ := τ.surjective s
    exact congrFun he s
  intro c hc he
  refine ⟨mem_filter.mpr ⟨mem_univ _,?_,?_⟩,?_⟩
  · exact fun s => ((mem_filter.mp hc).2.1 (τ s)).trans (exchange u s)
  · exact (HistBE50.perm τ c).trans (mem_filter.mp hc).2.2
  rw [←hu,←he]
  funext s
  change (c ((Equiv.Perm.extendDomain u (rowEmbed f i d)) (rowEmbed f i d s))).2 =
    (c (rowEmbed f i d (u s))).2
  rw [Equiv.Perm.extendDomain_apply_image]

end PaperB.Overlap107.Peel
#print axioms PaperB.Overlap107.Peel.uniform_row
