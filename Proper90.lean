module
public import Profile89
public import MatchBF50

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Penalty87
open Finset Real ModeBE50 SlotsBF50

variable {V α : Type*} [Fintype V] [Fintype α]

/-- The exterior marker does not impose a colour constraint on either endpoint. -/
def profileAllowed (blank : α) (i j : α × Bool × Bool) : Prop :=
  i.1 = blank ∨ j.1 = blank ∨ i.1 ≠ j.1

/-- Projecting the empirical law of the profile onto its first coordinate
recovers the empirical colour law, regardless of the two flags. -/
private lemma project_colours (c : V → α) (F Y : Finset V) (f : α → ℝ) :
    (∑ i, empirical (HistBE50.freq (profile c F Y)) (Fintype.card V) i * f i.1) =
      ∑ a, empirical (HistBE50.freq c) (Fintype.card V) a * f a := by
  simp only [empirical, div_mul_eq_mul_div, ← sum_div]
  rw [← HistBE50.collect (profile c F Y) (fun i => f i.1), ← HistBE50.collect c f]
  rfl

variable [DecidableEq α]

/-- Exactly the diagonal pairs of nonblank colours fail the edge test. -/
theorem profile_edge_mass (c : V → α) (blank : α) (F Y : Finset V)
    (hn : 0 < Fintype.card V) :
    MatchBF50.total (profileAllowed blank)
      (empirical (HistBE50.freq (profile c F Y)) (Fintype.card V)) =
      1 - ∑ a ∈ univ.erase blank,
        (empirical (HistBE50.freq c) (Fintype.card V) a)^2 := by
  let p := empirical (HistBE50.freq (profile c F Y)) (Fintype.card V)
  let q := empirical (HistBE50.freq c) (Fintype.card V)
  have hp : ∑ i, p i = 1 := (ModeBE50.law (HistBE50.total (profile c F Y)) hn).total
  have hq : ∑ a, q a = 1 := (ModeBE50.law (HistBE50.total c) hn).total
  have push (f : α → ℝ) : (∑ i, p i * f i.1) = ∑ a, q a * f a :=
    project_colours c F Y f
  have row (i : α × Bool × Bool) :
      (∑ j, if profileAllowed blank i j then p i * p j else 0) =
        p i * (1 - if i.1 = blank then 0 else q i.1) := by
    by_cases hi : i.1 = blank
    · simp [profileAllowed, hi, ← mul_sum, hp]
    have hx : (∑ j, p j * (if j.1 = i.1 then 1 else 0)) = q i.1 := by
      rw [push (fun a => if a = i.1 then 1 else 0)]
      simp
    rw [ite_eq_right hi, ← hp, ← hx, ← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro j _
    by_cases he : j.1 = i.1
    · simp [profileAllowed, hi, he]
    · simp [profileAllowed, he, Ne.symm he]
  unfold MatchBF50.total
  rw [Fintype.sum_prod_type]
  change (∑ i, ∑ j, if profileAllowed blank i j then p i * p j else 0) =
    1 - ∑ a ∈ univ.erase blank, q a ^ 2
  simp only [row]
  rw [push (fun a => 1 - if a = blank then 0 else q a)]
  simp only [mul_sub, mul_one, sum_sub_distrib, hq]
  congr 1
  rw [← add_sum_erase univ (fun a => q a * (if a = blank then 0 else q a)) (mem_univ blank)]
  simp only [ite_true, mul_zero, zero_add]
  apply sum_congr rfl
  intro a ha
  rw [ite_eq_right (mem_erase.mp ha).1, sq]

/-- Unconditioned probability of properness for a fixed partial colouring.
Only the colour is tested, so no restriction on the flag sets is necessary. -/
theorem proper_profile_upper (c : V → α) (blank : α) (F Y : Finset V)
    {d m : ℕ} (h : Fintype.card V * d = 2*m) (hm : 0 < m)
    (ha : 2 ≤ Fintype.card α) :
    prob (d := d) (m := m) (succeeds (profileAllowed blank) (profile c F Y)) ≤
      exp (budget (α × Bool × Bool) m) *
        (1 - (1 - fractionOf (exterior c blank))^2 / ((Fintype.card α : ℝ)-1))^m := by
  have hn : 0 < Fintype.card V := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, zero_mul] at h
    omega
  let q := empirical (HistBE50.freq c) (Fintype.card V)
  let p := empirical (HistBE50.freq (profile c F Y)) (Fintype.card V)
  have hp : DrawO50.Law p := ModeBE50.law (HistBE50.total (profile c F Y)) hn
  have he : 0 ≤ MatchBF50.total (profileAllowed blank) p := by
    unfold MatchBF50.total
    apply sum_nonneg
    intro i _
    split
    · exact mul_nonneg (hp.nonneg _) (hp.nonneg _)
    · exact le_rfl
  refine (MatchBF50.upper (profileAllowed blank) (profile c F Y) h hm).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he ?_ m) (exp_pos _).le)
  dsimp only [p]
  rw [profile_edge_mass c blank F Y hn]
  apply sub_le_sub_left
  have hq : ∑ a, q a = 1 := (ModeBE50.law (HistBE50.total c) hn).total
  have hblank : q blank = fractionOf (exterior c blank) := by
    unfold q empirical HistBE50.freq fractionOf exterior
    congr 3
    ext
    simp
  have hsum : ∑ a ∈ univ.erase blank, q a = 1 - fractionOf (exterior c blank) := by
    rw [sum_erase_eq_sub (mem_univ blank), hq, hblank]
  have hcard : ((univ.erase blank).card : ℝ) = (Fintype.card α : ℝ)-1 := by
    rw [card_erase_of_mem (mem_univ blank), card_univ, Nat.cast_sub (by omega), Nat.cast_one]
  have ha' : 1 < (Fintype.card α : ℝ) := by exact_mod_cast (show 1 < Fintype.card α by omega)
  have cs := sum_mul_sq_le_sq_mul_sq (univ.erase blank) (fun _ => (1 : ℝ)) q
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, hcard, hsum] at cs
  rw [div_le_iff₀ (sub_pos.mpr ha'), mul_comm]
  exact cs

end PaperB.Penalty87

#print axioms PaperB.Penalty87.profile_edge_mass
#print axioms PaperB.Penalty87.proper_profile_upper
