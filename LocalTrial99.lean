module
public import LocalCap99

@[expose] public section

/-! Adapted from Forecast45, First45, Local45, Fibre45 in the pinned library.
The window hypothesis now uses the mean bound from the finite rate test.
Original proofs with that hypothesis propagated are kept in separate namespaces. -/

/-! A uniform list estimate valid after every possible extra draw gives the
    actual prediction for the entire first experiment. -/
noncomputable section
open Real Finset
open scoped Classical
open Rare44 (ind ind_pos ind_neg ind_nonneg)
open PaperB Independent44 Root44 Marked44 Compose44 Clipped44 Bounded44 BandWindow99 BandPredict99
open Steps44 (v z)
open Loss44 (tol)
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
open Cutoff45 Mask45

namespace BandForecast99

variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} (L : V → Finset C) (ℓ : ℝ)

def forecast (A : Finset V) (s : LState G L) (g : V) (i : Fin 5) : Prop :=
  (∀ j : Fin 4, i = j.castSucc → Pass L ℓ A s g j) ∧
  (i = 4 → EndPass L ℓ A s g)

def fresh (A : Finset V) (s : LState G L) (i : C) : ℝ :=
  ∏ y : ↥A, (1 - vec L (lim ℓ) s y.1 i)

variable {L ℓ} {A D : Finset V} {g : V} {s : LState G L}
  {K r R B a : ℝ} {k : ℕ} {i : Fin 5}

lemma supp_avg {Ω : Type*} [Fintype Ω] (ν : Ω → ℝ)
    (hν0 : ∀ t, 0 ≤ ν t) (hν1 : ∑ t, ν t = 1)
    {f : Ω → ℝ} {b : ℝ} (h : ∀ t, 0 < ν t → f t ≤ b) : ∑ t, ν t * f t ≤ b := by
  calc
    _ ≤ ∑ t, ν t * b := by
      apply sum_le_sum
      intro t _
      rcases (hν0 t).eq_or_lt with he | hp
      · simp only [← he, zero_mul, le_refl]
      · exact mul_le_mul_of_nonneg_left (h t hp) hp.le
    _ = b := by rw [← sum_mul, hν1, one_mul]

/-- No conditions need to be verified on zero-probability neighbour outputs. -/
theorem conclude (H : Window (Fintype.card C) ℓ K r R B a k i)
    (hI : Indep G (A ∪ D)) (hd : Disjoint A D) (hAg : A ⊆ G.nb g)
    (cert : ∀ t, 0 < (experiment L D (lim ℓ)).P s t →
       Cap (fresh L ℓ A t) (rootSet L (lim ℓ) A t g) a (cut C R ℓ B a k)) :
    forecast L ℓ (A ∪ D) s g i := by
  let b := cut C R ℓ B a k
  let W := (experiment L D (lim ℓ)).P s
  have h0 := (experiment L D (lim ℓ)).nonneg s
  have h1 := (experiment L D (lim ℓ)).stochastic s
  have hA : Indep G A := Split45.indep_mono hI subset_union_left
  have hz (t : LState G L) (ht : 0 < W t) : b ≤ Marked44.Z L (lim ℓ) A t g :=
    (mask_cap L (lim ℓ) (mask L (lim ℓ) A t g) (cert t ht)).1
  constructor
  · intro j he
    subst i
    have hb : z (v j.castSucc) - 1 / 100000 ≤ b / ℓ := H.hb
    have hb0 := Steps44.b_ge_009 j H.pos hb
    constructor
    · rw [Draw44.hit_eq_expect, Split45.split_expect L _ hI hd]
      apply supp_avg _ h0 h1
      intro t ht
      exact marked_001 L _ hA hAg t H.pos.le (hb0.trans (hz t ht))
    · let E := 2 * (exp (-(tol ^ 2 * b / 4)) + exp (-ℓ / 10^6))
      have hE : ℓ * E ≤ 1 / 10000 := by
        have hx := Loss44.tiny H.hmin (y:=-(tol^2*b/4)) (by unfold tol; linarith [H.pos])
        have hy := Loss44.tiny H.hmin (y:= -ℓ/10^6) (by linarith [H.pos])
        unfold E
        linarith
      have hj := avg_sq_le h0 h1 (fun t c =>
        Draw44.expect (experiment L A (lim ℓ)) (fun u => output L ℓ u g c) t)
      simp only [Split45.split_expect L _ hI hd]
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hj.trans ?_) H.pos.le)
        (Steps44.ell_rhs_lt_step j H.pos (by norm_num [tol] : tol < 1)
          hb (Loss44.factors H.small.1.le H.small.2.1) hE)
      apply supp_avg _ h0 h1
      intro t ht
      exact uniform_sq hA hAg t (mask L (lim ℓ) A t g) H.pos hb0 (cert t ht)
  · intro he
    subst i
    have hb0 := Steps44.b_ge_0306 H.pos H.hb
    unfold EndPass
    rw [Draw44.hit_eq_expect, Split45.split_expect L _ hI hd]
    apply supp_avg _ h0 h1
    intro t ht
    exact marked_030 L _ hA hAg t H.pos.le (hb0.trans (hz t ht))

lemma stable_lists (hI : Indep G (A ∪ D)) {t : LState G L}
    (ht : 0 < (experiment L D (lim ℓ)).P s t) (y : ↥A) :
    act L t y.1 = act L s y.1 := by
  have hD : Indep G D := Split45.indep_mono hI subset_union_right
  have hoff := (support L _ hD ht).1
  exact act_congr L hI (mem_union_left _ y.2) (fun v hv => hoff v (fun hx => hv (mem_union_right _ hx)))

end BandForecast99
#print axioms BandForecast99.conclude
#print axioms BandForecast99.stable_lists
end

/-! # BandFirst99: the deterministic initial cap

At the first step there is no preliminary randomness: the miss probabilities at the root are
`∏_{y ∈ A} (1 - vec y i)`.  When every `y ∈ A` has an actual list of size at least `0.30 ℓ`
no site is skipped, each `vec y` is uniform on its list, and the cap window applies with a
single (trivial) outcome per child.  The tail bound is `< 1`, so the cap holds. -/

noncomputable section
open scoped Classical
open Real Finset PaperB Independent44 Marked44 Root44 Clipped44
open Rare44 (ind)
open Compose44 BandWindow99
open Steps44 (v)

set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

namespace BandFirst99
open BandPredict99 Cutoff45 Mask45

variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
  (L : V → Finset C) (ℓ : ℝ) {A : Finset V} {K r R B a : ℝ} {k : ℕ}

/-- A non-skipped `vec` is the uniform output. -/
lemma vec_output (s : LState G L) (y : V) (hy : lim ℓ ≤ (act L s y).card) (i : C) :
    vec L (lim ℓ) s y i = output L ℓ s y i := by
  rw [redraw L ℓ s y hy, vec, ite_eq_right (show ¬skip L (lim ℓ) s y from not_lt.mpr hy)]

lemma vec_sq (s : LState G L) (y : V) (hy : lim ℓ ≤ (act L s y).card) :
    ∑ i, vec L (lim ℓ) s y i ^ 2 = 1 / ((act L s y).card : ℝ) := by
  simp only [vec_output L ℓ s y hy, output]
  rw [Draw44.unif_sq,
    eff_of_not_skip L (lim ℓ) (show ¬skip L (lim ℓ) s y from not_lt.mpr hy)]

theorem first (H : Window (Fintype.card C) ℓ K r R B a k 0) (s : LState G L)
    (hn : (A.card : ℝ) ≤ exp ℓ)
    (hbig : ∀ j ∈ A, 30 / 100 * ℓ ≤ ((act L s j).card : ℝ))
    (T : Finset C) (hk : (univ \ T).card ≤ k) :
    Cap (fun i => ∏ y : ↥A, (1 - vec L (lim ℓ) s y.1 i)) T a (cut C R ℓ B a k) := by
  have hl := H.pos
  have hlim : ∀ y : ↥A, lim ℓ ≤ (act L s y.1).card := fun y =>
    active.mpr (by linarith [hbig y.1 y.2])
  have hcard : ∀ y : ↥A, 1 / ((act L s y.1).card : ℝ) ≤ (10 / 3) / ℓ := fun y => by
    have h := hbig y.1 y.2
    rw [div_le_div_iff₀ (by linarith) hl]
    linarith
  let μ : ∀ _ : ↥A, Unit → ℝ := fun _ _ => 1
  let h : ∀ _ : ↥A, Unit → C → ℝ := fun y _ i => vec L (lim ℓ) s y.1 i
  have E : Trials μ h ℓ 0 := by
    refine ⟨fun _ _ => zero_le_one, fun _ => by simp [μ], ?_, ?_, ?_, ?_, ?_⟩
    · intro y _ c
      show 0 ≤ vec L (lim ℓ) s y.1 c
      rw [vec_output L ℓ s y.1 (hlim y)]
      exact nn L ℓ s y.1 c
    · intro y _ c
      show vec L (lim ℓ) s y.1 c ≤ 100 / ℓ
      rw [vec, ite_eq_right (show ¬skip L (lim ℓ) s y.1 from not_lt.mpr (hlim y))]
      have hpos : (0 : ℝ) < (act L s y.1).card := by linarith [hbig y.1 y.2]
      calc
        _ ≤ 1 / ((act L s y.1).card : ℝ) := by
          apply div_le_div_of_nonneg_right _ hpos.le
          unfold ind; split_ifs <;> norm_num
        _ ≤ (10 / 3) / ℓ := hcard y
        _ ≤ 100 / ℓ := div_le_div_of_nonneg_right (by norm_num) hl.le
    · intro y _
      show ∑ c, vec L (lim ℓ) s y.1 c ≤ 1
      simp only [vec_output L ℓ s y.1 (hlim y), total, le_refl]
    · simpa using hn
    · have hpm : ∀ (y : ↥A) c, pm μ h y c = vec L (lim ℓ) s y.1 c := fun y c => by
        simp [pm, μ, h]
      simp only [hpm]
      rw [Finset.sum_comm]
      simp only [vec_sq L ℓ s _ (hlim _)]
      calc
        _ ≤ ∑ _y : ↥A, (10 / 3) / ℓ := sum_le_sum fun y _ => hcard y
        _ = (A.card : ℝ) * ((10 / 3) / ℓ) := by simp
        _ ≤ exp ℓ * ((10 / 3) / ℓ) := mul_le_mul_of_nonneg_right hn (by positivity)
        _ ≤ v 0 * exp ℓ / ℓ := by
          rw [mul_div_assoc', mul_comm (exp ℓ)]
          apply div_le_div_of_nonneg_right _ hl.le
          apply mul_le_mul_of_nonneg_right _ (exp_pos ℓ).le
          simp [v]; norm_num
  have tail := (window_cap H E).tail k
  set ω : ∀ _ : ↥A, Unit := fun _ => ()
  have hω : ∀ ω' : (∀ _ : ↥A, Unit), ω' = ω := fun _ => funext fun _ => rfl
  have tail := le_trans (Finset.single_le_sum
    (f := fun ω' => prodP μ ω' * ind (capBad h a (capLow (Fintype.card C) R (100 / ℓ) B 1 a k) k ω'))
    (fun ω' _ => mul_nonneg (prodP_nonneg μ (fun _ _ => zero_le_one) ω') (Rare44.ind_nonneg _))
    (mem_univ ω)) tail
  have hp : prodP μ ω = 1 := by simp [prodP, μ]
  simp only [hp, one_mul] at tail
  have ha := H.small.1
  have hlt : exp (-((1 : ℝ) ^ 2 / (8 * exp ℓ * a ^ 2))) < 1 :=
    (exp_lt_exp.mpr (neg_lt_zero.mpr (by positivity))).trans_eq exp_zero
  have hgood : ¬ capBad h a (capLow (Fintype.card C) R (100 / ℓ) B 1 a k) k ω := by
    intro hb
    rw [Rare44.ind_pos hb] at tail
    linarith
  by_contra bad
  exact hgood ⟨T, subset_univ _, hk, bad⟩

end BandFirst99

#print axioms BandFirst99.vec_output
#print axioms BandFirst99.vec_sq
#print axioms BandFirst99.first
end

/-! A rare-event estimate obtained directly from graph redraws. -/
noncomputable section
open Real Finset
open scoped Classical
open Rare44 (ind ind_pos ind_neg ind_nonneg)
open PaperB Independent44 Root44 Marked44 Compose44 Clipped44 Bounded44 BandWindow99 BandPredict99
open Steps44 (v z)
open Loss44 (tol)
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
open BandForecast99 Cutoff45 Mask45 Groups45

namespace BandLocal99
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
  {L : V → Finset C} {ℓ K r R B a : ℝ} {k : ℕ}
  {A S : Finset V} {g : V} {s : LState G L}

lemma removal (hskip : ∑ y : ↥A, ind (skip L (lim ℓ) s y.1) ≤ exp ℓ / ℓ^3)
    (hcost : ((univ \ L g).card : ℝ) + ((G.nb g \ A).card : ℝ) + exp ℓ / ℓ^3 ≤ k) :
    (univ \ rootSet L (lim ℓ) A s g).card ≤ k := by
  have hb := budget L (lim ℓ) A s g
  have ha : ((univ \ rootSet L (lim ℓ) A s g).card : ℝ) ≤ k := by linarith
  exact_mod_cast ha

/-- First step, with no assumption on a child distribution. -/
theorem initial (H : Window (Fintype.card C) ℓ K r R B a k 0)
    (hS : Indep G S) (hAS : A ⊆ S) (hAg : A ⊆ G.nb g)
    (hn : (A.card : ℝ) ≤ exp ℓ)
    (hbig : ∀ j ∈ A, 30 / 100 * ℓ ≤ ((act L s j).card : ℝ))
    (hcost : ((univ \ L g).card : ℝ) + ((G.nb g \ A).card : ℝ) + exp ℓ / ℓ^3 ≤ k) :
    Pass L ℓ S s g 0 := by
  have he : A ∪ (S \ A) = S := union_sdiff_of_subset hAS
  have hI : Indep G (A ∪ (S \ A)) := he.symm ▸ hS
  rw [← he]
  suffices h : forecast L ℓ (A ∪ (S \ A)) s g 0 from h.1 0 rfl
  apply conclude H hI disjoint_sdiff_self_right hAg
  intro t ht
  have hbig' (y : V) (hy : y ∈ A) : 30 / 100 * ℓ ≤ ((act L t y).card : ℝ) := by
    rw [stable_lists hI ht ⟨y,hy⟩]
    exact hbig y hy
  apply BandFirst99.first L ℓ H t hn hbig'
  apply removal _ hcost
  have hh (y : ↥A) : ind (skip L (lim ℓ) t y.1) = 0 := by
    apply ind_neg
    apply not_lt.mpr
    exact active.mpr (by linarith [H.pos, hbig' y y.2])
  simp only [hh, sum_const_zero]
  have := H.pos
  positivity

/-- For each retained good child y we redraw the branch Y y. No assumptions
    about product representations or missing-colour identities are needed. -/
theorem selected (j : Fin 4) (H : Window (Fintype.card C) ℓ K r R B a k j.succ)
    (hS : Indep G S) (hAS : A ⊆ S) (hAg : A ⊆ G.nb g)
    (hn : (A.card : ℝ) ≤ exp ℓ)
    (Y : ↥A → Finset V) (hu : Indep G (univ.biUnion Y))
    (hd : Pairwise fun y z => Disjoint (Y y) (Y z))
    (hnb : ∀ y : ↥A, ∀ v ∈ G.nb y.1, v ∈ univ.biUnion Y → v ∈ Y y)
    (hp : ∀ y : ↥A, Pass L ℓ (Y y) s y.1 j)
    (hcost : ((univ \ L g).card : ℝ) + ((G.nb g \ A).card : ℝ) + exp ℓ / ℓ^3 ≤ k) :
    (experiment L (univ.biUnion Y) (lim ℓ)).hit
      (fun t => ¬ forecast L ℓ S t g j.succ) s ≤ exp (-(exp ℓ / ℓ^10)) := by
  obtain ⟨htr, hsk⟩ := Trials45.trials (ℓ := ℓ) Y s j H.pos hn hp
  rw [hit_product L (lim ℓ) Y s hu hd]
  refine BandFailure99.failure H htr hsk (fun ω => forecast L ℓ S (assemble L (lim ℓ) Y s hu ω) g j.succ) ?_
  intro ω hcount hgood
  have he : A ∪ (S \ A) = S := union_sdiff_of_subset hAS
  have hI : Indep G (A ∪ (S \ A)) := he.symm ▸ hS
  rw [← he]
  apply conclude H hI disjoint_sdiff_self_right hAg
  intro t ht
  have hact (y : ↥A) : act L t y.1 = act L (ω y).1 y.1 :=
    (stable_lists hI ht y).trans (act_eq_child L (lim ℓ) Y s hu hd ω y y.1 (hnb y))
  have hs (y : ↥A) : skip L (lim ℓ) t y.1 = Trials45.sk L ℓ Y s y (ω y) := by
    unfold Trials45.sk skip
    rw [hact y]
  have hk : (univ \ rootSet L (lim ℓ) A t g).card ≤ k :=
    removal (by simp only [hs]; exact hcount) hcost
  have hf : fresh L ℓ A t = Xp (Trials45.h L ℓ Y s) ω := by
    funext i
    unfold fresh Xp
    exact prod_congr rfl fun y _ => congrArg (fun z : ℝ => 1-z) (vec_eq L (lim ℓ) (hact y) i)
  rw [hf]
  by_contra bad
  exact hgood ⟨_, subset_univ _, hk, bad⟩

end BandLocal99
#print axioms BandLocal99.initial
#print axioms BandLocal99.selected
end

/-! Selection inside a fixed second-level experiment. -/
noncomputable section
open Real Finset
open scoped Classical
open Rare44 (ind ind_pos ind_neg ind_nonneg)
open PaperB Independent44 Root44 Marked44 Compose44 Clipped44 Bounded44 BandWindow99 BandPredict99
open Steps44 (v z)
open Loss44 (tol)
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
open BandForecast99 Cutoff45 Shape45

namespace BandFibre99

variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
  {L : V → Finset C} {ℓ K r R B a : ℝ} {k : ℕ}
  {g p x : V} {s t : LState G L}

/-- A bound on a subexperiment that is uniform on the entire fibre. -/
theorem extend {W U : Finset V} {m : ℕ} (hU : Indep G U) (hW : W ⊆ U)
    (s : LState G L) (P : LState G L → Prop) (b : ℝ)
    (ht : ∀ t, lab L U m t = lab L U m s → (experiment L W m).hit P t ≤ b) :
    (experiment L U m).hit P s ≤ b := by
  have he : W ∪ (U \ W) = U := union_sdiff_of_subset hW
  have hi : Indep G (W ∪ (U \ W)) := he.symm ▸ hU
  rw [← he, Draw44.hit_eq_expect, Split45.split_expect L m hi disjoint_sdiff_self_right]
  apply supp_avg _ ((experiment L (U \ W) m).nonneg s) ((experiment L (U \ W) m).stochastic s)
  intro t h
  have hd : Indep G (U \ W) := Split45.indep_mono hU sdiff_subset
  obtain ⟨hoff, hon⟩ := support L m hd h
  apply ht t
  apply (lab_eq_iff L hU m s t).mpr
  constructor
  · exact fun v hv => hoff v (fun h' => hv (sdiff_subset h'))
  · intro v hv
    by_cases hw : v ∈ U \ W
    · exact hon v hw
    · rw [hoff v hw]
      unfold eff
      split_ifs
      · simp
      · exact mem_act_self L s v

lemma invariant (y : V) (hy : y ∈ I G g p x)
    (hl : lab L (U G g p x) (lim ℓ) t = lab L (U G g p x) (lim ℓ) s)
    (j : Fin 4) :
    Pass L ℓ (S G y g x) t y j ↔ Pass L ℓ (S G y g x) s y j := by
  rw [S_child_eq G hy]
  exact Stable45.stable L ℓ (U_indep G g p x) (fun v hv => mem_biUnion.mpr ⟨y,hy,hv⟩)
    (child_out G hy) (fun v hv hu => child_local G hy hv hu) hl j

lemma law_eq {A : Finset V} {m : ℕ} (hI : Indep G A)
    (hs : 0 < (experiment L A m).P s t) : lab L A m t = lab L A m s :=
  (lab_eq_iff L hI m s t).mpr (support L m hI hs)

def faults (L : V → Finset C) (ℓ : ℝ) (g p x : V) (j : Fin 4) (s : LState G L) : Finset V :=
  (I G g p x).filter (fun y => ¬ Pass L ℓ (S G y g x) s y j)

lemma count_stable (hl : lab L (U G g p x) (lim ℓ) t = lab L (U G g p x) (lim ℓ) s)
    (j : Fin 4) : faults L ℓ g p x j t = faults L ℓ g p x j s :=
  filter_congr fun y hy => not_congr (invariant y hy hl j)

/-- The fixed second projection, with all retained branches present. -/
theorem rare (j : Fin 4) (H : Window (Fintype.card C) ℓ K r R B a k j.succ)
    (g p x : V) (s : LState G L) (w : ℝ)
    (hn : ((G.nb g).card : ℝ) ≤ exp ℓ)
    (hcost : ((univ \ L g).card : ℝ) + ((G.nb g \ I G g p x).card : ℝ) + w +
      exp ℓ / ℓ^3 ≤ k) :
    (experiment L (U G g p x) (lim ℓ)).hit
      (fun t => ((faults L ℓ g p x j t).card : ℝ) ≤ w ∧
        ¬ forecast L ℓ (S G g p x) t g j.succ) s ≤ exp (-(exp ℓ / ℓ^10)) := by
  have hi := U_indep G g p x
  by_cases few : ((faults L ℓ g p x j s).card : ℝ) ≤ w
  swap
  · unfold Rare44.Experiment.hit
    refine le_trans (b:=∑ _ : LState G L, (0:ℝ)) ?_ (by simp; positivity)
    apply sum_le_sum
    intro t _
    rcases ((experiment L (U G g p x) (lim ℓ)).nonneg s t).eq_or_lt with he | hpos
    · simp only [← he, zero_mul, le_refl]
    · have hh := count_stable (law_eq hi hpos) j
      simp only [hh]
      rw [ind_neg (by intro h; exact few h.1), mul_zero]
  let F := faults L ℓ g p x j s
  let A := I G g p x \ F
  have hA : A ⊆ I G g p x := sdiff_subset
  have hAS := hA.trans (I_sub_S G g p x)
  have hAg := hAS.trans (S_sub G g p x)
  have hAn : (A.card : ℝ) ≤ exp ℓ := (Nat.cast_le.mpr (card_le_card hAg)).trans hn
  let Y' := fun y : ↥A => Y G g y.1
  let W := univ.biUnion Y'
  have hw : W ⊆ U G g p x := by
    intro v hv
    obtain ⟨y, _, hy⟩ := mem_biUnion.mp hv
    exact mem_biUnion.mpr ⟨y.1, hA y.2, hy⟩
  have hcnt : ((G.nb g \ A).card : ℝ) ≤ ((G.nb g \ I G g p x).card : ℝ) +
      ((faults L ℓ g p x j s).card : ℝ) := by
    have hsub : G.nb g \ A ⊆ (G.nb g \ I G g p x) ∪ F := by
      intro y hy
      obtain ⟨hyn, hyA⟩ := mem_sdiff.mp hy
      by_cases hf : y ∈ F
      · exact mem_union_right _ hf
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hyn, fun i => hyA (mem_sdiff.mpr ⟨i,hf⟩)⟩)
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  apply extend hi hw
  intro t ht
  have hp (y : ↥A) : Pass L ℓ (Y' y) t y.1 j := by
    have hy := hA y.2
    change Pass L ℓ (Y G g y.1) t y.1 j
    rw [← S_child_eq G hy, invariant y.1 hy ht j]
    by_contra hno
    exact (mem_sdiff.mp y.2).2 (mem_filter.mpr ⟨hy,hno⟩)
  obtain ⟨hu, hd, hnb, -⟩ := branch_data G hA
  refine (hit_mono _ (F := fun r => ¬ forecast L ℓ (S G g p x) r g j.succ)
    (fun _ h => h.2) t).trans ?_
  exact BandLocal99.selected j H (S_indep G g p x) hAS hAg hAn Y' hu hd
    (fun y => (hnb y).2) hp (by linarith)
end BandFibre99
#print axioms BandFibre99.extend
#print axioms BandFibre99.rare
end

