module
public import JSGroupBernoulli

@[expose] public section

/-! A failed reserve test is a union of tails on individual colour classes. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107.Peel
open Finset SlotsBF50 Real Filter
set_option maxHeartbeats 1200000

variable {q n m d : ℕ} {a : ℝ} {f : Fin n → Fin q} {w : Slots m → Fin q}
    {g : Stub (Fin n) d → Bool} {C : Stub (Fin n) d → Label (Fin q)}

def lowEarly (a : ℝ) (C : Stub (Fin n) d → Label (Fin q)) (g : Stub (Fin n) d → Bool)
    (i : Label (Fin q)) :=
  i ≠ i.swap ∧ ((earlyBits C g i).card : ℝ) ≤ 27/10*a*(pool univ C i).card

def highRisk (f : Fin n → Fin q) (a : ℝ) (C : Stub (Fin n) d → Label (Fin q))
    (g : Stub (Fin n) d → Bool) (i : Label (Fin q)) :=
  i ≠ i.swap ∧ 6/5*a*(pool univ C i).card ≤ ((affected f C g i).card : ℝ)

def crowded (f : Fin n → Fin q) (a : ℝ) (C : Stub (Fin n) d → Label (Fin q))
    (g : Stub (Fin n) d → Bool) (i : Fin q) :=
  ⌈a*HistBE50.freq f i⌉₊ ≤ (univ.filter fun x => f x = i ∧ weakBits f C g x).card

def overloaded (f : Fin n → Fin q) (a : ℝ) (C : Stub (Fin n) d → Label (Fin q))
    (i : Label (Fin q)) :=
  i ≠ i.swap ∧ ∃ S : Finset (Fin n), (∀ v ∈ S, f v = i.1) ∧
    (S.card:ℝ) ≤ a*HistBE50.freq f i.1 ∧
    6/5*a*(pool univ C i).card ≤ (((pool univ C i).filter fun s => s.1 ∈ S).card : ℝ)

theorem risk_split (hc : C ∈ assignments d f w) {i : Label (Fin q)}
    (hh : highRisk f a C g i) : overloaded f a C i ∨ crowded f a C g i.1 := by
  by_cases h : crowded f a C g i.1
  · exact Or.inr h
  let S := univ.filter (fun x => f x = i.1 ∧ weakBits f C g x)
  have hs : (S.card:ℝ) ≤ a*HistBE50.freq f i.1 :=
    (lt_of_not_ge (fun hx => h (Nat.ceil_le.mpr hx))).le
  refine Or.inl ⟨hh.1,S,fun v hv => (mem_filter.mp hv).2.1,hs,hh.2.trans (Nat.cast_le.mpr ?_)⟩
  apply card_le_card
  intro s hs
  obtain ⟨hp,hv⟩ := mem_filter.mp hs
  have ho : f s.1 = i.1 :=
    ((mem_filter.mp hc).2.1 s).symm.trans (congrArg Prod.fst (in_pool.mp hp).2)
  exact mem_filter.mpr ⟨hp,mem_filter.mpr ⟨mem_univ _,ho,hv⟩⟩

theorem unsafe_split (hc : C ∈ assignments d f w)
    (hh : unsafeBits f C g) : ∃ i, lowEarly a C g i ∨ highRisk f a C g i := by
  unfold unsafeBits at hh
  push Not at hh
  obtain ⟨i,hi,h⟩ := hh
  have he : ((pool univ C i.swap).card:ℝ) = (pool univ C i).card := by
    rcases i with ⟨s,t⟩
    rw [Prod.swap_prod_mk,assignment_pool hc,assignment_pool hc,JSCore.pool,JSCore.pool,add_comm]
  by_contra! hn
  have hu := lt_of_not_ge (fun h => (hn i).1 ⟨hi,h⟩)
  have hl := lt_of_not_ge (fun h => (hn i).2 ⟨hi,h⟩)
  have hr := lt_of_not_ge (fun h => (hn i.swap).2 ⟨by simpa using hi.symm,h⟩)
  rw [he] at hr
  have hb := Nat.cast_le (α:=ℝ) |>.mpr h
  rw [Nat.cast_add] at hb
  linarith only [hu,hl,hr,hb]

theorem unsafe_three (hc : C ∈ assignments d f w)
    (hh : unsafeBits f C g) : ∃ i, lowEarly a C g i ∨ overloaded f a C i ∨ crowded f a C g i.1 := by
  obtain ⟨i,h⟩ := unsafe_split hc hh
  exact ⟨i,h.imp_right (risk_split hc)⟩

end PaperB.Overlap107.Peel
#print axioms PaperB.Overlap107.Peel.unsafe_split
#print axioms PaperB.Overlap107.Peel.unsafe_three
