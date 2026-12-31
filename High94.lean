module
public import Flag94
public import Small94

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real Penalty87 Tables92 Rare44

variable {V C : Type*} [Fintype V] [Nonempty V] [Fintype C] [DecidableEq C]
    {c : V → C} {F : Finset V} {ℓ a b fmin : ℝ}

/-- For any masks supported in Z, the high-flexibility alternative and
the second local test rule out more than 0.002 n short active lists. -/
theorem exclude_short (D : Lists c F) (G : Network V) (blank : C) (A : V → Finset C)
    (Z : Finset V) (hl : 2 ≤ ℓ) (hA : ∀ x ∉ Z, A x = univ)
    (h : UpperX50.Upper G ℓ 1024) (hm : columns D ℓ)
    (ho : (∑ x, ((omitted G F (retained G F x) x).card:ℝ)) ≤ Fintype.card V)
    (ha : 40000 ≤ a*ℓ^2) (hd : 160000 ≤ releaseRate*a*ℓ)
    (hb : b ≤ ℓ) (hb' : b ≤ releaseRate*a/4*ℓ)
    (hz : (Z.card:ℝ) ≤ (Fintype.card V:ℝ)/10000) (hf : fmin ≤ 1/1000)
    (hu : (Fintype.card V:ℝ)/1000 ≤
        ((univ.filter fun x => (missing G c blank x:ℝ) ≤ ℓ).card:ℝ) →
      ((univ.filter fun x => (released G c F (required c blank) x:ℝ) <
        a*ℓ^2).card:ℝ) ≤ (Fintype.card V:ℝ)/10000)
    (ht : D.localTest G hl (active c blank) (short G blank A b) fmin) :
    ¬manyShort G blank A b c := by
  intro hs
  have hu' := hu (short_flag G blank A c Z hA hb hz hs)
  obtain ⟨E,he,hout⟩ := D.large blank hl (retained G F) (retained_sub G F) h hm ho ha hu'
  let p (x : V) := D.kernel G hl x (fun s => ind (short G blank A b s x))
  have hp (x : V) (_ : x ∈ active c blank) : p x ≤ 1 :=
    (kernel_ind D G hl x _).2
  have ht' (x : V) (_ : x ∈ active c blank) (hx : x ∉ Z) (hn : x ∉ E) :
      p x ≤ exp (-(releaseRate*a*ℓ/16)) :=
    (large_low D G blank A hl x (hA x hx) hb').trans (hout x hn)
  have hr := charge_short (active c blank) Z E p (exp_pos _).le he hp ht'
  exact not_lt_of_ge (local_short (Nat.cast_nonneg _) hz
    (tail_small (by linarith only [hl]) hd) hf hr ht) hs

end PaperB.Redraw93
#print axioms PaperB.Redraw93.exclude_short
