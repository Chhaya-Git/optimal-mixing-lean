module
public import LowerU50

@[expose] public section

/-! For a colour with too small a projected long-list mass, all but
at most 900n/ℓ eligible roots have a small incoming sum. A short
user blocks at most d roots. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Frame45 Independent44 Rare44
open Roots50 Usage50 AtomBudget50 Incoming50 ObserveU50
namespace HighU50
set_option maxHeartbeats 1900000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {x : V} {ℓ K R : ℝ}

def Few (R ℓ : ℝ) (s : LState G L) :=
  ∀ i, exp ℓ * mass (shortUser R ℓ s i) ≤ scale V ℓ

lemma blockers (H : Frame G L ℓ K) (s : LState G L) (i : C) (h : Few R ℓ s) :
    mass (blocked R ℓ s i) ≤ scale V ℓ := by
  have h1 (v : V) : ind (blocked R ℓ s i v) ≤ ∑ y ∈ G.nb v, ind (shortUser R ℓ s i y) := by
    by_cases hb : blocked R ℓ s i v
    · rw [ind_pos hb]
      obtain ⟨y,hy,he⟩ := hb
      exact (ind_pos he).symm.trans_le (single_le_sum
        (f:=fun y => ind (shortUser R ℓ s i y)) (fun _ _ => ind_nonneg _) hy)
    rw [ind_neg hb]
    exact sum_nonneg fun _ _ => ind_nonneg _
  refine (sum_le_sum fun v _ => h1 v).trans (le_trans ?_ (h i))
  rw [Square50.transpose (G:=G) (fun _ y => ind (shortUser R ℓ s i y)),mass,mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (H.deg y) (ind_nonneg _)

lemma concentration (H : Frame G L ℓ K) (hR : 1 ≤ R) (hc : 2 * cap R ≤ ℓ)
    (h : ∀ v, G.nb v ⊆ A.nb v) (hb : Centred45.residual A (exp ℓ))
    (s : LState G L) (i : C)
    (hm : exp ℓ * (∑ y, z R ℓ s i y) < 9 * log ℓ * Fintype.card V) :
    mass (high R ℓ s i) ≤ 900 * scale V ℓ := by
  let p := z R ℓ s i
  let n := (Fintype.card V:ℝ)
  let c := exp ℓ/n * ∑ y, p y
  let D v := (∑ y ∈ A.nb v, p y) - c
  have hp := H.pos
  have h1 : R ≤ log ℓ := by
    rw [Real.le_log_iff_exp_le hp]
    unfold cap at hc
    have he : exp R ≤ exp (4*R) := exp_le_exp.mpr (by linarith)
    linarith [exp_pos R]
  have hl : 0 < log ℓ := by linarith
  have pn (y : V) : 0 ≤ p y := (bounds _ _ _ _ _).1
  have ht : exp ℓ * (∑ y, p y) < 9 * log ℓ * n := hm
  have hn : 0 < n := pos_of_mul_pos_right
    ((mul_nonneg (exp_pos ℓ).le (sum_nonneg fun y _ => pn y)).trans_lt ht) (by positivity)
  have h2 : c ≤ 9*log ℓ := by
    unfold c
    rw [div_mul_eq_mul_div,div_le_iff₀ hn]
    exact ht.le
  have h3 (v : V) : ind (high R ℓ s i v) * (log ℓ)^2 ≤ D v ^ 2 := by
    by_cases he : high R ℓ s i v
    · rw [ind_pos he,one_mul]
      have hh : 10*log ℓ ≤ ∑ y ∈ A.nb v, p y :=
        (le_of_lt he).trans (sum_le_sum_of_subset_of_nonneg (h v) (fun y _ _ => pn y))
      exact pow_le_pow_left₀ hl.le (by unfold D; linarith only [hh,h2]) _
    rw [ind_neg he, zero_mul]
    exact sq_nonneg _
  have h4 : ℓ * (∑ y, p y ^ 2) ≤ log ℓ * ∑ y, p y := by
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun y _ => ?_
    have h5 : p y ≤ R/ℓ := capped hR hp s i y
    rw [le_div_iff₀ hp] at h5
    linarith only [mul_le_mul_of_nonneg_right (h5.trans h1) (pn y)]
  have h5 := (sum_le_sum (s:=univ) fun v _ => h3 v).trans (hb p)
  rw [← sum_mul] at h5
  apply le_of_mul_le_mul_right _ (show 0 < (log ℓ)^2 * ℓ by positivity)
  change mass (high R ℓ s i) * _ ≤ 900 * (n/ℓ) * _
  rw [mul_assoc (900:ℝ),div_mul_eq_mul_div]
  have h6 : n * ((log ℓ)^2*ℓ)/ℓ = n * (log ℓ)^2 := by field_simp
  rw [h6]
  unfold mass
  linarith only [mul_le_mul_of_nonneg_right h5 hp.le,mul_le_mul_of_nonneg_left h4 (exp_pos ℓ).le,
    mul_le_mul_of_nonneg_right ht.le hl.le]

end HighU50
#print axioms HighU50.blockers
#print axioms HighU50.concentration
