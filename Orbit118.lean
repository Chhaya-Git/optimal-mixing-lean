module
public import Polynomial118

@[expose] public section

/-! Only the two constant sign assignments have unit modulus. Their phases are the corresponding signs raised to d. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C : Type} [Fintype C] {d : ℕ} {N : C → Finset C}
  {E : C → (Fin d → C) → Prop} {μ : marked118 C d → ℝ}
  {t : reps118 N → ℂ}

theorem series_sign118 [Nonempty C] (hs : ∀ a b, b ∈ N a ↔ a ∈ N b)
    (hc : ∀ a b, ∃ c, c ∈ N a ∧ c ∈ N b)
    (hsp : spare118 d N E) (hm : Law μ)
    (hp : ∀ a z, E a z → 0 < μ (a,z))
    (ht : ∀ e, ‖t e‖ = 1) (he : ‖series118 N μ t‖ = 1) :
    (∀ e, t e = 1) ∨ (∀ e, t e = -1) := by
  rw [series_eq118 _ ht] at he
  obtain ⟨s,hs',hs''⟩ := phase_sign118 hs hc hsp hm hp
    (directed_norm118 ht) (directed_neg118 ht) he
  have hg (e : reps118 N) : t e = s :=
    (directed_at118 t e).symm.trans (hs'' _ _ e.property.1)
  rcases hs' with h|h
  · exact Or.inl (fun e => (hg e).trans h)
  exact Or.inr (fun e => (hg e).trans h)

theorem series_at118 (hs : ∀ a b, b ∈ N a ↔ a ∈ N b)
    (hn : ∀ a, a ∉ N a) (hm : Law μ)
    (hl : ∀ a z, 0 < μ (a,z) → ∀ i, z i ∈ N a)
    (ht : ∀ e, ‖t e‖ = 1) {s : ℂ} (hs' : s = 1 ∨ s = -1) (ht' : ∀ e, t e = s) :
    series118 N μ t = s^d := by
  have hd (a b : C) (hb : b ∈ N a) : directed118 N t a b = s := by
    obtain ⟨⟨e,u⟩,he⟩ := label_range118 hs hn hb
    have h := (directed_at118 t e).trans (ht' e)
    cases u
    · change e.val = (a,b) at he
      rwa [he] at h
    change e.val.swap = (a,b) at he
    have hk : e.val = (b,a) := by rw [←Prod.swap_swap e.val,he]; rfl
    rw [hk] at h
    have hh := directed_neg118 ht a b
    change directed118 N t b a = s at h
    rw [h] at hh
    rcases hs' with rfl|rfl
    · simpa using hh
    simpa using congrArg Neg.neg hh
  rw [series_eq118 _ ht,char118]
  have hm' : (∑ p, (μ p:ℂ)) = 1 := by rw [←Complex.ofReal_sum,hm.total,Complex.ofReal_one]
  calc
    _ = ∑ p, (μ p:ℂ) * s^d := by
      refine sum_congr rfl fun p _ => ?_
      rcases (hm.nn p).eq_or_lt with h|h
      · simp [←h]
      have hw (i : Fin d) (_ : i ∈ univ) := hd _ _ (hl p.1 p.2 h i)
      rw [wordPhase118,prod_congr rfl hw,prod_const,card_univ,Fintype.card_fin]
    _ = _ := by rw [←sum_mul,hm',one_mul]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.series_sign118
#print axioms PaperB.Overlap107.series_at118
