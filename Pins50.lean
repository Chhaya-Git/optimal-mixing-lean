module
public import Forms50
public import Graph45

@[expose] public section

/-! Cut the edges at prescribed vertices. Independent labels on
these isolated vertices give every completion the same number of
lifts. All averages and one-site rates are preserved. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Moves49 Rates49 Graph49
open PaperB.Fibres Frame45 Spectral45 Flags.Secant.Adaptive
namespace Pins50
set_option maxHeartbeats 1700000
variable {V C : Type*} [Fintype V] [Fintype C] (G : Network V) (U : Finset V)
    (i : G.State C)

def free := Free45.cut G Uᶜ

def lists (x : V) : Finset C :=
  if x ∈ U then univ.filter (fun a => ∀ y ∈ G.nb x, y ∉ U → a ≠ i.val y) else univ

abbrev Space := LState (free G U) (lists G U i)
abbrev Fibre := {t : G.State C // G.pin U t = G.pin U i}

lemma sub (x : V) : (free G U).nb x ⊆ G.nb x :=
  fun _ h => ((Free45.mem_cut G).mp h).2.2

lemma edge (x y : V) : y ∈ (free G U).nb x ↔ x ∈ U ∧ y ∈ U ∧ y ∈ G.nb x := by
  simp only [free, Free45.mem_cut, mem_compl, not_not]

lemma bans {h : ℕ} {ℓ : ℝ} (hc : sparseClosed G.nb h Uᶜ) (hh : (h:ℝ) ≤ ℓ^2)
    (h1 : 1 ≤ ℓ) (x : V) : ((univ \ lists G U i x).card : ℝ) + 1 ≤ ℓ^2 := by
  by_cases hx : x ∈ U
  · have hs : univ \ lists G U i x ⊆ ((G.nb x) ∩ Uᶜ).image i.val := by
      intro c h
      have hv := (mem_sdiff.mp h).2
      rw [lists, ite_eq_left hx, mem_filter] at hv
      by_contra hn
      exact hv ⟨mem_univ _,fun y hy hu he => hn
        (mem_image.mpr ⟨y,mem_inter.mpr ⟨hy,mem_compl.mpr hu⟩,he.symm⟩)⟩
    have h0 : ((G.nb x) ∩ Uᶜ).card + 1 ≤ h := hc x (by simpa)
    refine le_trans ?_ hh
    exact_mod_cast (Nat.add_le_add_right ((card_le_card hs).trans card_image_le) 1).trans h0
  · simpa [lists,hx] using (one_le_pow₀ h1 : 1 ≤ ℓ^2)

lemma frame {h : ℕ} {ℓ K : ℝ} (H : Frame G (fun _ => (univ : Finset C)) ℓ K)
    (hc : sparseClosed G.nb h Uᶜ) (hh : (h:ℝ) ≤ ℓ^2) :
    Frame (free G U) (lists G U i) ℓ K :=
  Inherit45.frame_of_subgraph H (sub G U) (fun x =>
    le_trans (le_add_of_nonneg_right zero_le_one)
      (bans G U i hc hh (by linarith [H.min]) x))

def restore (s : Space G U i) : G.State C :=
  ⟨fun x => if x ∈ U then s.1.val x else i.val x, by
    intro x y hy
    by_cases hx : x ∈ U <;> by_cases hz : y ∈ U <;> simp only [hx,hz,↓reduceIte]
    · exact s.1.2 _ _ ((edge G U _ _).mpr ⟨hx,hz,hy⟩)
    · have h := s.2 x
      rw [lists, ite_eq_left hx, mem_filter] at h
      exact h.2 _ hy hz
    · have h := s.2 y
      rw [lists, ite_eq_left hz, mem_filter] at h
      exact (h.2 _ ((G.sym _ _).mp hy) hx).symm
    · exact i.2 _ _ hy⟩

lemma restored (s : Space G U i) : G.pin U (restore G U i s) = G.pin U i :=
  G.pin_eq.mpr fun x hx => ite_eq_right hx

def lift (s : Fibre G U i) (v : ↥(Uᶜ) → C) : Space G U i :=
  ⟨⟨fun x => if h : x ∈ Uᶜ then v ⟨x,h⟩ else s.1.val x, by
    intro x y hy
    obtain ⟨hx,hz,he⟩ := (edge G U _ _).mp hy
    simp only [mem_compl,hx,hz,not_true_eq_false,↓reduceDIte]
    exact s.1.2 _ _ he⟩,by
    intro x
    by_cases hx : x ∈ U
    · simp only [lists,hx,ite_true,mem_filter,mem_univ,true_and,mem_compl,
        not_true_eq_false,↓reduceDIte]
      intro y hy hn
      rw [← G.pin_eq.mp s.2 _ hn]
      exact s.1.2 _ _ hy
    · simp [lists,hx]⟩

def split : Space G U i ≃ (Fibre G U i × (↥(Uᶜ) → C)) where
  toFun s := (⟨restore G U i s,restored G U i s⟩, fun x => s.1.val x)
  invFun p := lift G U i p.1 p.2
  left_inv s := by
    refine Subtype.ext (Subtype.ext (funext fun x => ?_))
    by_cases hx : x ∈ U <;> simp [lift,restore,hx]
  right_inv p := by
    refine Prod.ext (Subtype.ext (Subtype.ext (funext fun x => ?_))) (funext fun v => ?_)
    · by_cases hx : x ∈ U
      · simp [restore,lift,hx]
      · simp [restore,lift,hx,G.pin_eq.mp p.1.2 x hx]
    · simp [lift, mem_compl.mp v.2]

lemma allowed (s : Space G U i) (x : V) (hx : x ∈ U) :
    act (lists G U i) s x = G.legal x (restore G U i s) := by
  ext c
  rw [act,mem_filter,lists,ite_eq_left hx,mem_filter,G.allowed]
  simp only [mem_univ,true_and,edge,hx,restore]
  constructor
  · rintro ⟨hp,hf⟩ y hy
    split_ifs with h
    · exact hf y ⟨h,hy⟩
    · exact hp y hy h
  · intro h
    exact ⟨fun y hy hn => by simpa [hn] using h y hy,
      fun y hy => by simpa [hy.1] using h y hy.2⟩

theorem average (f : G.State C → ℝ) :
    ∑ s : Space G U i, f (restore G U i s) =
      (Fintype.card (Space G U i) : ℝ) *
        fibreMean (G.pin U) G.uniform (G.pin U i) f := by
  let B := Fibre G U i
  let D := ↥(Uᶜ) → C
  have h1 : ∑ s : Space G U i, f (restore G U i s) =
      (∑ s : B, f s.1) * Fintype.card D := by
    refine ((split G U i).sum_comp (fun p => f p.1.1)).trans ?_
    rw [Fintype.sum_prod_type]
    simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum]
    exact mul_comm _ _
  have e (g : G.State C → ℝ) :
      (∑ s, @ite ℝ (G.pin U s = G.pin U i) (Classical.propDecidable _) (g s) 0) = ∑ s : B, g s.1 := by
    trans ∑ s, if G.pin U s = G.pin U i then g s else 0
    · refine sum_congr rfl fun s _ => ?_
      by_cases h : G.pin U s = G.pin U i <;> simp [h]
    rw [← sum_filter]
    exact sum_subtype _ (fun s => by simp) _
  have hp := G.uniform_pos i
  have hi : Nonempty B := ⟨⟨i,rfl⟩⟩
  have hn : 0 < (Fintype.card B:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [h1,fibreMean,fibreMass,e (fun s => G.uniform s * f s), e G.uniform,
    Fintype.card_congr (split G U i), Fintype.card_prod,Nat.cast_mul]
  change _ = ((Fintype.card B:ℝ) * Fintype.card D) *
    ((∑ s : B, G.uniform i * f s.1) / ∑ _s : B, G.uniform i)
  rw [← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  field_simp

end Pins50
#print axioms Pins50.frame
#print axioms Pins50.split
#print axioms Pins50.allowed
#print axioms Pins50.average
