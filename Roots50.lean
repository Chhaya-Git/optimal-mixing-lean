module
public import Select50

@[expose] public section

/-! Eligible centres avoid the mark and have a full permanent
list and an independent nonempty neighbourhood. We redraw the
neighbours with a list cutoff, optionally followed by the centre. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Frame45 Independent44 Rare44
open AtomBudget50 RootFlow50 Long50 Usage50 Burden50 Column50
open Forecast50
namespace Roots50
set_option maxHeartbeats 2100000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {x v y : V} {ℓ K R : ℝ}

def eligible (G : Network V) (L : V → Finset C) (x v : V) :=
  v ≠ x ∧ x ∉ G.nb v ∧ (G.nb v).Nonempty ∧ Indep G (G.nb v) ∧ L v = univ

abbrev Root (G : Network V) (L : V → Finset C) (x : V) := {v // eligible G L x v}

def cutoff (R ℓ : ℝ) := ⌈ℓ/R⌉₊

def N (R ℓ : ℝ) (v : Root G L x) :=
  lab (G:=G) L (G.nb v.1) (cutoff R ℓ)

def centre (v : Root G L x) := lab (G:=G) L {v.1} 0

def stay (_v : Root G L x) := lab (G:=G) L ∅ 0

def colour (i : C) (v : Root G L x) (s : LState G L) := s.1.val v.1 = i

def modest (ℓ : ℝ) (v : Root G L x) (s : LState G L) := ((act L s v.1).card:ℝ) ≤ ℓ^2

def observed (ℓ : ℝ) (x : V) (s : LState G L) :=
  ∑ v : Root G L x, ind (modest ℓ v s)

def bulk (R ℓ : ℝ) (x : V) (s : LState G L) :=
  prediction stay (N R ℓ) (modest ℓ : Root G L x → _) s

def use (R ℓ : ℝ) (x : V) (s : LState G L) (i : C) :=
  prediction centre (N R ℓ) (colour i : Root G L x → _) s

def row (R ℓ : ℝ) (v : Root G L x) (s : LState G L) :=
  (experiment L (G.nb v.1) (cutoff R ℓ)).hit (modest ℓ v) s

def atom (R ℓ : ℝ) (v : Root G L x) (s : LState G L) (i : C) :=
  Draw44.expect (experiment L (G.nb v.1) (cutoff R ℓ))
    (fun t => (Branch50.draw t v.1).p i) s

lemma row_eq (R ℓ : ℝ) (v : Root G L x) (s : LState G L) :
    pair (stay v) (N R ℓ v) (modest ℓ v) s = row R ℓ v s := by
  unfold pair stay N
  rw [show Fibre44.redraw (lab (G:=G) L ∅ 0) = experiment (G:=G) L ∅ 0 from rfl,
    Product48.empty]
  rfl

lemma atom_eq (R ℓ : ℝ) (v : Root G L x) (s : LState G L) (i : C) :
    pair (centre v) (N R ℓ v) (colour i v) s = atom R ℓ v s i := by
  have h (t : LState G L) :
      Draw44.expect (Fibre44.redraw (centre v)) (fun r => ind (colour i v r)) t =
        (Branch50.draw t v.1).p i := by
    change (experiment L {v.1} 0).hit (fun r => r.1.val v.1 = i) t = _
    rw [site_law L 0 (Telescope49.single G v.1) t (mem_singleton_self _) i,
      Branch50.draw,Draw44.unif_p]
    split_ifs <;> simp
  unfold pair
  rw [funext h]
  rfl

lemma bulk_eq (R ℓ : ℝ) (x : V) (s : LState G L) :
    bulk R ℓ x s = ∑ v : Root G L x, row R ℓ v s :=
  sum_congr rfl fun v _ => row_eq R ℓ v s

lemma use_eq (R ℓ : ℝ) (x : V) (s : LState G L) (i : C) :
    use R ℓ x s i = ∑ v : Root G L x, atom R ℓ v s i :=
  sum_congr rfl fun v _ => atom_eq R ℓ v s i

omit [Fintype V] in
lemma unit (v : Root G L x) (s : LState G L) : ∑ i, ind (colour i v s) ≤ 1 := by
  rw [sum_eq_single (s.1.val v.1),ind_pos (show colour (s.1.val v.1) v s from rfl)]
  · intro i _ h; exact ind_neg (Ne.symm h)
  · simp

lemma skip_eq (hR : 1 ≤ R) (hl : 0 < ℓ) (s : LState G L) (y : V) :
    skip L (cutoff R ℓ) s y ↔ small R ℓ s y := by
  have h := Rates49.size s y
  have hp : 0 < R := by linarith
  rw [skip,cutoff,← not_le, Nat.ceil_le,not_le,Long50.small,div_lt_div_iff₀ hl h,
    lt_div_iff₀ hp]
  rw [mul_comm R,one_mul]

end Roots50
#print axioms Roots50.bulk_eq
#print axioms Roots50.use_eq
#print axioms Roots50.skip_eq
