module
public import BatchBB50

@[expose] public section

/-! Clear one colour from an active set by decreasing its number of users. -/
noncomputable section
open scoped Classical
open Finset Real PaperB RangeF50 ScopeH50 PartialZ50 ActiveZ50 WindowZ50 HypBA50 PlanBA50
open Flags.Secant.Adaptive Relation
namespace ClearBB50
set_option maxHeartbeats 1800000
variable {V C : Type*} [Fintype V] [Fintype C]
  {G : Network V} {x y : V} {S T W U X Y Z : Finset V} {A B : Finset C}
  {σ : V → C} {L c f : V → Finset C} {i j : C} {d n k q m : ℕ}
  {ℓ r R M : ℝ} {s t a : G.State C} {h : ℕ}
def group (S : Finset V) (σ : V → C) (i : C) := S.filter fun x => σ x = i

omit [Fintype V] [Fintype C] in
lemma mem : x ∈ group S σ i ↔ x ∈ S ∧ σ x = i := mem_filter

lemma one (H : Range n d q ℓ) : 1 ≤ (n:ℝ)/d^5 := by
  rw [le_div_iff₀ (pow_pos H.data.hd _),one_mul]
  exact (pow_le_pow_right₀ (by linarith [H.data.hl,H.data.high]) (by decide : 5 ≤ 6)).trans H.size

variable (hs : S ⊆ U) (hi : ∀ x ∈ S, i ∉ L x)
include hs hi

lemma reduce (P : Problem G S s.val B L d ℓ)
    (hl : ∀ x ∈ S, L x ⊆ legal G Sᶜ s.val B x) (hn : (group S s.val i).Nonempty) :
    ∃ t, ReflTransGen (G.move U) s t ∧ (∀ x ∉ S, t.val x = s.val x) ∧
      Problem G S t.val B L d ℓ ∧ (∀ x ∈ S, L x ⊆ legal G Sᶜ t.val B x) ∧
      group S t.val i ⊂ group S s.val i := by
  obtain ⟨x,hx⟩ := hn
  have hx' : (({x} : Finset V).card:ℝ) ≤ Fintype.card V/(d:ℝ)^5 :=
    by rw [card_singleton,Nat.cast_one]; exact one P.range
  obtain ⟨t,h,ho,hx₁,ht⟩ := BatchBB50.path P hs hl hx'
  have he : ∀ y ∈ S, t.val y ∈ B := by
    intro y hy
    rcases ht y hy with e|e
    · rw [e]; exact P.color y hy
    exact (PartialZ50.mem.mp (hl y hy e)).1
  have hu : group S t.val i ⊆ group S s.val i := by
    intro y hy
    obtain ⟨hy,he⟩ := mem.mp hy
    rcases ht y hy with e|e
    · exact mem.mpr ⟨hy,e.symm.trans he⟩
    exact False.elim (hi y hy (he ▸ e))
  refine ⟨t,h,ho,⟨P.toConditions,fun x _ y h _ => t.property x y h,he,P.size,P.bans⟩,?_,
    (ssubset_iff_of_subset hu).mpr ⟨x,hx,?_⟩⟩
  · intro y hy j hj
    obtain ⟨hB,hv⟩ := PartialZ50.mem.mp (hl y hy hj)
    refine PartialZ50.mem.mpr ⟨hB,fun z hz hw => ?_⟩
    rw [ho z (mem_compl.mp hw)]
    exact hv z hz hw
  intro hz
  obtain ⟨hw,he⟩ := mem.mp hz
  exact hi x hw (he ▸ hx₁ x (mem_inter.mpr ⟨mem_singleton_self _,hw⟩))

theorem clear (P : Problem G S s.val B L d ℓ) (hl : ∀ x ∈ S, L x ⊆ legal G Sᶜ s.val B x) :
    ∃ t, ReflTransGen (G.move U) s t ∧ (∀ x ∉ S, t.val x = s.val x) ∧
      ∀ x ∈ S, t.val x ∈ B.erase i := by
  generalize ha : group S s.val i = A₀
  induction A₀ using Finset.strongInductionOn generalizing s with
  | _ A₀ ih =>
    by_cases hn : (group S s.val i).Nonempty
    · obtain ⟨t,hr,ho,Pt,ht,hu⟩ := reduce hs hi P hl hn
      rw [ha] at hu
      obtain ⟨a,h,he,hf⟩ := ih _ hu Pt ht rfl
      exact ⟨a,hr.trans h,fun x hx => (he x hx).trans (ho x hx),hf⟩
    exact ⟨s,.refl,fun _ _ => rfl,fun x hx => mem_erase.mpr
      ⟨fun he => hn ⟨x,mem.mpr ⟨hx,he⟩⟩,P.color x hx⟩⟩

end ClearBB50
#print axioms ClearBB50.clear
