module
public import Greedy145

@[expose] public section

/-! Reverse greedy filling on the skipped vertices. Any legal deletion
order works, and every legal choice of colour at insertion is safe. -/
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1400000
variable {n k b : ℕ} {G : Network (Fin n)} {S : Finset (Fin n)}
  {xs : List (Fin n)} {c : Fin n → Fin b} {v : Fin n}

def skipped146 (G : Network (Fin n)) (k : ℕ) : Finset (Fin n) :=
  univ.filter fun v => greedy145 G k v = none

/-- The list is in deletion order. -/
inductive Order146 (G : Network (Fin n)) (b : ℕ) : Finset (Fin n) → List (Fin n) → Prop
  | empty : Order146 G b ∅ []
  | step {S : Finset (Fin n)} {xs : List (Fin n)} {v : Fin n} (hv : v ∈ S) (hd : (G.nb v ∩ S).card < b)
      (rest : Order146 G b (S.erase v) xs) : Order146 G b S (v :: xs)

/-- The value of c outside the current set is immaterial. The deleted
vertex v receives a colour only after the remaining vertices are filled. -/
inductive Fill146 (G : Network (Fin n)) (b : ℕ) :
    Finset (Fin n) → List (Fin n) → (Fin n → Fin b) → Prop
  | empty (c : Fin n → Fin b) : Fill146 G b ∅ [] c
  | step {S : Finset (Fin n)} {xs : List (Fin n)} {v : Fin n} {c : Fin n → Fin b} (hv : v ∈ S) (hd : (G.nb v ∩ S).card < b)
      (rest : Fill146 G b (S.erase v) xs c)
      (i : Fin b) (hi : ∀ y ∈ G.nb v ∩ S, c y ≠ i) :
      Fill146 G b S (v :: xs) (Function.update c v i)

theorem order146 (h : ∀ T ⊆ S, T.Nonempty → ∃ x ∈ T, (G.nb x ∩ T).card < b) :
    ∃ xs, Order146 G b S xs := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with hS | hS
    · subst S
      exact ⟨[],.empty⟩
    obtain ⟨x,hx,hd⟩ := h S (Subset.refl _) hS
    obtain ⟨ys,hy⟩ := ih _ (erase_ssubset hx)
      (fun T ht => h T (ht.trans (erase_subset _ _)))
    exact ⟨x :: ys,.step hx hd hy⟩

theorem Order146.fill (ho : Order146 G b S xs) (hb : 0 < b) :
    ∃ c, Fill146 G b S xs c := by
  induction ho with
  | empty => exact ⟨_,.empty (fun _ => ⟨0,hb⟩)⟩
  | @step S xs v hv hd _ ih =>
    obtain ⟨f,hf⟩ := ih
    have free : ∃ i : Fin b, i ∉ (G.nb v ∩ S).image f := by
      by_contra! h
      have hs : (univ : Finset (Fin b)) ⊆ (G.nb v ∩ S).image f := fun i _ => h i
      have hle := (card_le_card hs).trans card_image_le
      rw [card_univ,Fintype.card_fin] at hle
      exact hd.not_ge hle
    obtain ⟨i,hi⟩ := free
    exact ⟨_,.step hv hd hf i (fun y hy he => hi (mem_image.mpr ⟨y,hy,he⟩))⟩

theorem Fill146.order (hf : Fill146 G b S xs c) : Order146 G b S xs := by
  induction hf with
  | empty => exact .empty
  | step hv hd _ _ _ ih => exact .step hv hd ih

theorem Fill146.proper (hf : Fill146 G b S xs c) :
    ∀ x ∈ S, ∀ y ∈ G.nb x, y ∈ S → c x ≠ c y := by
  induction hf with
  | empty => simp
  | @step S xs v f hv hd rest i hi ih =>
    intro x hx y hy hS
    by_cases hxv : x = v
    · subst x
      have hyv : y ≠ v := fun e => G.loopless v (e ▸ hy)
      rw [Function.update_self, Function.update_of_ne hyv]
      exact (hi y (mem_inter.mpr ⟨hy,hS⟩)).symm
    rw [Function.update_of_ne hxv]
    by_cases hyv : y = v
    · subst y
      rw [Function.update_self]
      exact hi x (mem_inter.mpr ⟨(G.sym x v).mp hy,hx⟩)
    rw [Function.update_of_ne hyv]
    exact ih x (mem_erase.mpr ⟨hxv,hx⟩) y hy (mem_erase.mpr ⟨hyv,hS⟩)

def combine146 (G : Network (Fin n)) (k : ℕ) (c : Fin n → Fin b)
    (v : Fin n) : Fin (k+b) :=
  finSumFinEquiv (match greedy145 G k v with
    | some i => Sum.inl i
    | none => Sum.inr (c v))

theorem Fill146.combined (hf : Fill146 G b (skipped146 G k) xs c) :
    G.proper (combine146 G k c) := by
  intro x y hy
  unfold combine146
  apply finSumFinEquiv.injective.ne
  cases hx : greedy145 G k x with
  | none =>
    cases hys : greedy145 G k y with
    | none =>
      exact fun he => hf.proper x (mem_filter.mpr ⟨mem_univ _,hx⟩) y hy
        (mem_filter.mpr ⟨mem_univ _,hys⟩) (Sum.inr.inj he)
    | some => simp
  | some i =>
    cases hys : greedy145 G k y with
    | none => simp
    | some j =>
      intro he
      exact proper145 hy hx (hys.trans (congrArg some (Sum.inl.inj he).symm))

/-- A run may stop at any time. Its existing choices must be legal. -/
inductive Prefix146 (G : Network (Fin n)) (b : ℕ) : Finset (Fin n) → List (Fin n) → Prop
  | stop (S : Finset (Fin n)) : Prefix146 G b S []
  | step {S : Finset (Fin n)} {xs : List (Fin n)} {v : Fin n}
      (hv : v ∈ S) (hd : (G.nb v ∩ S).card < b)
      (rest : Prefix146 G b (S.erase v) xs) : Prefix146 G b S (v :: xs)

/-- No legal sequence of deletions gets stuck under the degree hypothesis. -/
theorem Prefix146.complete (hp : Prefix146 G b S xs)
    (h : ∀ T ⊆ S, T.Nonempty → ∃ x ∈ T, (G.nb x ∩ T).card < b) :
    ∃ ys, Order146 G b S (xs ++ ys) := by
  induction hp with
  | stop => exact order146 h
  | @step S xs v hv hd _ ih =>
    obtain ⟨ys,ho⟩ := ih (fun T ht => h T (ht.trans (erase_subset v S)))
    exact ⟨ys,.step hv hd ho⟩

theorem Prefix146.success (hp : Prefix146 G b (skipped146 G k) xs)
    (hb : 0 < b) (h : ∀ T ⊆ skipped146 G k, T.Nonempty → ∃ x ∈ T, (G.nb x ∩ T).card < b) :
    ∃ ys c, Fill146 G b (skipped146 G k) (xs ++ ys) c ∧ G.proper (combine146 G k c) := by
  obtain ⟨ys,ho⟩ := hp.complete h
  obtain ⟨f,hf⟩ := ho.fill hb
  exact ⟨ys,f,hf,hf.combined⟩

theorem success146 (hb : 0 < b) (h : ∀ T ⊆ skipped146 G k,
    T.Nonempty → ∃ x ∈ T, (G.nb x ∩ T).card < b) :
    ∃ xs c, Fill146 G b (skipped146 G k) xs c ∧ G.proper (combine146 G k c) := by
  exact (Prefix146.stop _).success hb h

theorem state146 (hb : 0 < b) (h : ∀ T ⊆ skipped146 G k,
    T.Nonempty → ∃ x ∈ T, (G.nb x ∩ T).card < b) :
    Nonempty (G.State (Fin (k+b))) := by
  obtain ⟨_,f,_,hf⟩ := success146 hb h
  exact ⟨combine146 G k f,hf⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.order146
#print axioms PaperB.Overlap107.Order146.fill
#print axioms PaperB.Overlap107.Fill146.order
#print axioms PaperB.Overlap107.Fill146.proper
#print axioms PaperB.Overlap107.Fill146.combined
#print axioms PaperB.Overlap107.success146
#print axioms PaperB.Overlap107.state146
#print axioms PaperB.Overlap107.Prefix146.complete
#print axioms PaperB.Overlap107.Prefix146.success
