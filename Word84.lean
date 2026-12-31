module
public import Draw84

@[expose] public section

noncomputable section
namespace PaperB.Draw84
open Finset
open scoped Classical

/-- A word hits a set of names if every one occurs at some position. -/
def Hits {d k : ℕ} (S : Finset (Fin k)) (f : Fin d → Fin k) : Prop :=
  ∀ x ∈ S, ∃ y, f y = x

private lemma hits_cons {d k : ℕ} (S : Finset (Fin k)) (a : Fin k)
    (f : Fin d → Fin k) :
    Hits S ((Fin.consEquiv (n := d) (fun _ => Fin k)) (a, f)) ↔
      Hits (S.erase a) f := by
  simp only [Hits, Fin.exists_fin_succ, Fin.consEquiv_apply, Fin.cons_zero,
    Fin.cons_succ, mem_erase]
  constructor
  · intro h x hx
    exact (h x hx.2).resolve_left (Ne.symm hx.1)
  · intro h x hx
    by_cases ha : a = x
    · exact Or.inl ha
    · exact Or.inr (h x ⟨Ne.symm ha, hx⟩)

/-- Number of words of length d that hit S, viewed as a real number. -/
def hitCount {k : ℕ} (d : ℕ) (S : Finset (Fin k)) : ℝ :=
  ∑ f : Fin d → Fin k, if Hits S f then (1 : ℝ) else 0

private lemma hitCount_succ {k : ℕ} (d : ℕ) (S : Finset (Fin k)) :
    hitCount (d+1) S = ∑ a : Fin k, hitCount d (S.erase a) := by
  unfold hitCount
  rw [← Equiv.sum_comp (Fin.consEquiv (n := d) (fun _ => Fin k)), Fintype.sum_prod_type]
  simp only [hits_cons]

/-- The coverage recursion counts words with each specified name present. -/
theorem hitCount_eq_cover {k : ℕ} (hk : 0 < k) (d : ℕ) (S : Finset (Fin k)) :
    hitCount d S = (k : ℝ)^d * cover (1/(k : ℝ)) d S.card := by
  induction d generalizing S with
  | zero =>
    by_cases h : S = ∅
    · subst S
      simp [hitCount, Hits, cover]
    · obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr h
      have hnone (f : Fin 0 → Fin k) : ¬ Hits S f := by
        intro hf
        obtain ⟨y,_⟩ := hf x hx
        exact Fin.elim0 y
      simp [hitCount, hnone, cover, card_eq_zero, h]
  | succ d ih =>
    cases hc : S.card with
    | zero =>
      have h := card_eq_zero.mp hc
      subst S
      simp [hitCount, Hits, cover]
    | succ m =>
      let A := (k : ℝ)^d * cover (1/(k : ℝ)) d (m+1)
      let B := (k : ℝ)^d * cover (1/(k : ℝ)) d m
      have h (a : Fin k) : hitCount d (S.erase a) =
          A + (if a ∈ S then B - A else 0) := by
        rw [ih]
        by_cases ha : a ∈ S
        · simp [ha, card_erase_of_mem ha, hc, B]
        · simp [ha, hc, A]
      rw [hitCount_succ]
      simp_rw [h]
      rw [sum_add_distrib, ← sum_filter]
      have hf : (univ.filter (fun a => a ∈ S)) = S := by ext a; simp
      rw [hf, sum_const, sum_const, card_univ, Fintype.card_fin, hc,
        nsmul_eq_mul, nsmul_eq_mul, cover]
      have hk' : (k : ℝ) ≠ 0 := by positivity
      dsimp [A, B]
      push_cast
      field_simp
      ring


/-- The probability of hitting every name in S under the uniform word law. -/
theorem cover_eq_hits_fraction {k : ℕ} (hk : 0 < k) (d : ℕ) (S : Finset (Fin k)) :
    cover (1 / (k : ℝ)) d S.card =
      (Fintype.card {f : Fin d → Fin k // Hits S f} : ℝ) /
        (Fintype.card (Fin d → Fin k) : ℝ) := by
  have hc := hitCount_eq_cover hk d S
  unfold hitCount at hc
  rw [sum_boole] at hc
  rw [Fintype.card_subtype, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_pow, hc]
  have hk' : (k : ℝ) ≠ 0 := by positivity
  field_simp

/-- Uniform words hit every name exactly when their position map is surjective. -/
theorem p_eq_surjective_fraction (d k : ℕ) (hk : 0 < k) :
    p d k = (Fintype.card {f : Fin d → Fin k // Function.Surjective f} : ℝ) /
      (Fintype.card (Fin d → Fin k) : ℝ) := by
  have h : ∀ f : Fin d → Fin k, Hits univ f ↔ Function.Surjective f := by
    intro f
    simp [Hits, Function.Surjective]
  have hc := cover_eq_hits_fraction hk d (univ : Finset (Fin k))
  rw [card_univ, Fintype.card_fin, Fintype.card_subtype] at hc
  rw [Fintype.card_subtype]
  simpa only [p, h] using hc

end PaperB.Draw84
