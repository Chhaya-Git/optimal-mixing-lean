module
public import JSUpper

@[expose] public section

/-!
The counting implication requires only the analytic scale, a strict
profile bound, and the conclusion of the balanced local moment proof.
The first two are supplied explicitly, the last is derived below.
-/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset Filter EnsembleY50
set_option maxHeartbeats 1900000
variable {q d : ℕ}

structure ProfileCriterion (d q : ℕ) : Prop where
  scale : WideScale d q (2*log (q:ℝ)) ((d:ℝ)/q)
  strict : ∀ {x : Fin q → Fin q → ℝ} {P : Cell q → (Fin d → Cell q) → ℝ},
    Profile x P → ¬ Independent x P → phi x P < 2*Draw84.rate d q

theorem Profile.strictFromCriterion {x : Fin q → Fin q → ℝ}
    {P : Cell q → (Fin d → Cell q) → ℝ} (D : Profile x P)
    (hb : ProfileCriterion d q) (hn : ¬ Independent x P) : phi x P < 2*Draw84.rate d q :=
  hb.strict D hn

end PaperB.Overlap107

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1500000

variable {q d : ℕ} {x : Fin q → Fin q → ℝ}

variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

theorem pair_gap114_fromProfile (hq : 3 ≤ q) (hd : 0 < d)
    (hb : ProfileCriterion d q)
    {U : Set (Data114 d q)} (hu : IsOpen U)
    (hc : (flat114 q,productWord114 d) ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Z ∈ feasible114 d q, Z ∉ U → dev114 Z.1 < δ →
      phi Z.1 Z.2 ≤ 2*Draw84.rate d q - δ := by
  apply compact_gap114 (g:=fun Z => dev114 Z.1) feasible_compact114 hu phi_cont114
  · unfold dev114
    fun_prop
  intro Z hz ho he
  apply (profile114 hz hq hd he).strictFromCriterion hb
  intro hi
  have e : Z = (flat114 q,productWord114 d) := hi.data114
  exact ho (e.symm ▸ hc)

end PaperB.Overlap107

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1500000

variable {q d : ℕ} {x : Fin q → Fin q → ℝ}

variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

theorem spare114_fromProfile (_hq : 3 ≤ q)
    (hb : ProfileCriterion d q) :
    q+1 ≤ d := by
  have H := hb.scale
  have h : (q:ℝ)+1 ≤ d := by linarith only [H.dp,H.many]
  exact_mod_cast h

theorem both_gaps114_fromProfile (hq : 3 ≤ q)
    (hb : ProfileCriterion d q)
    {U : Set (OneData114 d q)} (hu : IsOpen U)
    (hc : (oneFlat114 q,oneWord114 d) ∈ U)
    {V : Set (Data114 d q)} (hv : IsOpen V)
    (hp : (flat114 q,productWord114 d) ∈ V) :
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧
      (∀ Z ∈ oneFeasible114 d q, Z ∉ U → onePhi114 Z.1 Z.2 ≤ Draw84.rate d q - δ) ∧
      (∀ Z ∈ feasible114 d q, Z ∉ V → near114 Z.1 ε →
        phi Z.1 Z.2 ≤ 2*Draw84.rate d q - δ) := by
  have hd := spare114_fromProfile hq hb
  obtain ⟨u,hu',huu⟩ := one_gap114 hq (by omega) hu hc
  obtain ⟨v,hv',hvv⟩ := pair_gap114_fromProfile hq (by omega) hb hv hp
  have qp : (0:ℝ) < q := Nat.cast_pos.mpr (by omega)
  refine ⟨v/(4*q), min u v,by positivity,lt_min hu' hv',?_,?_⟩
  · exact fun Z hz ho => (huu Z hz ho).trans (sub_le_sub_left (min_le_left _ _) _)
  intro Z hz ho hn
  have ht : dev114 Z.1 < v := by
    refine hn.bound.trans_lt ?_
    rw [show 2*(q:ℝ)*(v/(4*q)) = v/2 by field_simp; norm_num]
    linarith only [hv']
  exact (hvv Z hz ho ht).trans (sub_le_sub_left (min_le_right _ _) _)

end PaperB.Overlap107

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1900000

open Filter

variable {d q : ℕ}

theorem window_gap117_fromProfile (hq : 3 ≤ q)
    (hb : ProfileCriterion d q) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop,
      (∀ Z ∈ oneFeasible114 d q, Z ∉ oneBall117 d q (window117 n) →
        onePhi114 Z.1 Z.2 ≤ Draw84.rate d q - mOne117 q/10*(window117 n)^2) ∧
      (∀ Z ∈ feasible114 d q, Z ∉ twoBall117 d q (window117 n) → near114 Z.1 ε →
        phi Z.1 Z.2 ≤ 2*Draw84.rate d q - mTwo117 q/10*(window117 n)^2) := by
  have H := hb.scale
  obtain ⟨_,hd,hp,ho,ht⟩ := H.params117
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hp
  obtain ⟨hu,hc⟩ := one_ball117 hq hd (radius_pos117 hd' ho)
  obtain ⟨hv,hp'⟩ := two_ball117 hq hd (radius_pos117 hd' ht)
  obtain ⟨ε,δ,hε,hδ,h₁,h₂⟩ := both_gaps114_fromProfile hq hb hu hc hv hp'
  have small (M : ℝ) : ∀ᶠ n in atTop, M/10*(window117 n)^2 ≤ δ := by
    have hh := (window_tendsto117.pow 2).const_mul (M/10)
    rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at hh
    exact hh.eventually (ge_mem_nhds hδ)
  refine ⟨ε,hε,?_⟩
  filter_upwards [small (mOne117 q),small (mTwo117 q)] with n hn hm
  constructor
  · intro Z hz ho'
    by_cases h : Z ∈ oneBall117 d q (radius117 d (mOne117 q))
    · exact (H.quadratic_one117 hz h).trans (sub_le_sub_left
        (mul_le_mul_of_nonneg_left (energy_far117 (window_nn117 n) ho') (by positivity)) _)
    exact (h₁ Z hz h).trans (sub_le_sub_left hn _)
  intro Z hz ht' hε'
  by_cases h : Z ∈ twoBall117 d q (radius117 d (mTwo117 q))
  · exact (H.quadratic_two117 hz h).trans (sub_le_sub_left
      (mul_le_mul_of_nonneg_left (energy_far117 (window_nn117 n) ht') (by positivity)) _)
  exact (h₂ Z hz h hε').trans (sub_le_sub_left hm _)

end PaperB.Overlap107

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1900000

open Filter

variable {d q : ℕ}

theorem tails117_fromProfile (hq : 3 ≤ q)
    (hb : ProfileCriterion d q) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (k : ℕ) (η : ℝ), 0 < η → ∃ n₀ : ℕ,
      ∀ (V J : Type) [Fintype V] [Nonempty V] [Fintype J]
        (e : J × Bool ≃ V × Fin d), n₀ ≤ Fintype.card V →
      let n := Fintype.card V
      (n:ℝ)^k * exp (-(n:ℝ)*Draw84.rate d q) *
        pairMean115 e (singleSet115 V d q (oneBall117 d q (window117 n))ᶜ) < η ∧
      (n:ℝ)^k * exp (-(n:ℝ)*(2*Draw84.rate d q)) *
        pairMean115 e (pairedSet115 V d q
          {Z | Z ∉ twoBall117 d q (window117 n) ∧ near114 Z.1 ε}) < η := by
  obtain ⟨ε,hε,hw⟩ := window_gap117_fromProfile hq hb
  obtain ⟨_,_,hd,h₁,h₂⟩ := (hb.scale).params117
  refine ⟨ε,hε,?_⟩
  intro k η hη
  obtain ⟨n₀,hn⟩ := eventually_atTop.1 (hw.and
    ((window_small117 q d k h₁ hη).and (window_small117 (q*q) d k h₂ hη)))
  refine ⟨n₀,?_⟩
  intro V J _ _ _ e hV
  obtain ⟨⟨ha,hb'⟩,h₃,h₄⟩ := hn _ hV
  dsimp only
  rw [pairMean_eq115,pairMean_eq115]
  constructor
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (h₃ (Draw84.rate d q))
    exact single_count115 e hd (fun Z hz ho => ha Z hz ho)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (h₄ (2*Draw84.rate d q))
  exact paired_count115 e hd (fun Z hz ho => hb' Z hz ho.1 ho.2)

end PaperB.Overlap107

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1900000

variable {d q : ℕ}

private theorem single_in118 {V : Type} [Fintype V] {U : Set (OneData114 d q)}
    {f : V → Fin q × (Fin d → Fin q)} (hv : ∀ v, validOne114 (f v).1 (f v).2)
    (h : singleData115 f ∈ U) : f ∈ singleSet115 V d q U :=
  mem_filter.mpr ⟨mem_univ _,hv,h⟩

private theorem pair_in118 {V : Type} [Fintype V] {U : Set (Data114 d q)}
    {f : V → Cell q × (Fin d → Cell q)} (hv : ∀ v, valid (f v).1 (f v).2)
    (h : pairedData115 f ∈ U) : f ∈ pairedSet115 V d q U :=
  mem_filter.mpr ⟨mem_univ _,hv,h⟩

theorem reduce118_fromProfile (hq : 3 ≤ q)
    (hb : ProfileCriterion d q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
    ∀ (k : ℕ) (η : ℝ), 0 < η → ∃ n₀ : ℕ,
      ∀ (V J : Type) [Fintype V] [Nonempty V] [Fintype J]
        (e : J × Bool ≃ V × Fin d), n₀ ≤ Fintype.card V →
      let n := Fintype.card V
      (n:ℝ)^k * exp (-(n:ℝ)*Draw84.rate d q) *
        |pairMean115 e (singleSet115 V d q (balancedOne118 d q ε)) -
          central118 J oneN117 (singleSet115 V d q (oneBall117 d q (window117 n)))| < η ∧
      (n:ℝ)^k * exp (-(n:ℝ)*(2*Draw84.rate d q)) *
        |pairMean115 e (pairedSet115 V d q (balancedTwo118 d q ε)) -
          central118 J twoN117 (pairedSet115 V d q (twoBall117 d q (window117 n)))| < η := by
  obtain ⟨δ,hδ,ht⟩ := tails117_fromProfile hq hb
  have hd : 0 < d := by have := spare114_fromProfile hq hb; omega
  refine ⟨δ,hδ,?_⟩
  intro ε he hεδ k η hη
  obtain ⟨n₁,h₁⟩ := inside118 hq hd he
  obtain ⟨n₂,h₂⟩ := ht k η hη
  refine ⟨max n₁ n₂,?_⟩
  intro V J _ _ _ e hV
  obtain ⟨ha,hb'⟩ := h₁ V ((max_le_iff.mp hV).1)
  obtain ⟨hc,hd'⟩ := h₂ V J e ((max_le_iff.mp hV).2)
  dsimp only
  rw [←single_central118 e hd,←paired_central118 e hd]
  constructor
  · have h := diff118 e (singleSet115 V d q (oneBall117 d q (window117 (Fintype.card V))))
      (singleSet115 V d q (balancedOne118 d q ε))
      (singleSet115 V d q (oneBall117 d q (window117 (Fintype.card V)))ᶜ)
      (fun f hf => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hf).2.1,ha f hf⟩)
      (fun _ hf hn => single_in118 (mem_filter.mp hf).2.1
        (fun ho => hn (single_in118 (mem_filter.mp hf).2.1 ho)))
    rw [abs_of_nonneg h.1]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h.2 (by positivity)) hc
  have h := diff118 e (pairedSet115 V d q (twoBall117 d q (window117 (Fintype.card V))))
    (pairedSet115 V d q (balancedTwo118 d q ε))
    (pairedSet115 V d q {Z | Z ∉ twoBall117 d q (window117 (Fintype.card V)) ∧ near114 Z.1 δ})
    (fun f hf => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hf).2.1,hb' f hf⟩)
    (by
      intro f hf hn
      obtain ⟨_,hv,hf'⟩ := mem_filter.mp hf
      exact pair_in118 hv ⟨(fun ho => hn (pair_in118 hv ho)),
        (fun i => (hf'.1 i).le.trans hεδ),(fun i => (hf'.2 i).le.trans hεδ)⟩)
  rw [abs_of_nonneg h.1]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h.2 (by positivity)) hd'

end PaperB.Overlap107

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1900000

variable {d q : ℕ}

theorem moments118_fromProfile (hq : 3 ≤ q)
    (hb : ProfileCriterion d q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
    ∀ (k : ℕ) (η : ℝ), 0 < η → ∃ n₀ : ℕ,
      ∀ (V J : Type) [Fintype V] [Nonempty V] [Fintype J]
        (e : J × Bool ≃ V × Fin d), n₀ ≤ Fintype.card V →
      let n := Fintype.card V
      (n:ℝ)^k * |exp (-(n:ℝ)*Draw84.rate d q) * moment118 e q ε 1 -
        localMean118 V J oneN117 (mOne117 q) (oneμ118 d q)| < η ∧
      (n:ℝ)^k * |exp (-(n:ℝ)*(2*Draw84.rate d q)) * moment118 e q ε 2 -
        localMean118 V J twoN117 (mTwo117 q) (twoμ118 d q)| < η := by
  obtain ⟨δ,hδ,ht⟩ := reduce118_fromProfile hq hb
  have hd : q-1 ≤ d := by have := spare114_fromProfile hq hb; omega
  refine ⟨δ,hδ,?_⟩
  intro ε he hεδ k η hη
  obtain ⟨n₀,hn⟩ := ht ε he hεδ k η hη
  refine ⟨n₀,?_⟩
  intro V J _ _ _ e hV
  have h := hn V J e hV
  dsimp only at h ⊢
  rw [first_moment118,square_moment118] at h
  rw [←scaled_one118 e hq hd,←scaled_two118 e hq hd,←mul_sub,←mul_sub]
  simp only [abs_mul,abs_of_pos (exp_pos _),←mul_assoc,moment118,pow_one]
  simpa only [←mul_assoc] using h

end PaperB.Overlap107

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1900000

variable {d q : ℕ}

theorem moment_upper121_fromProfile (hq : 3 ≤ q)
    (hb : ProfileCriterion d q) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ → ∃ n₀ : ℕ,
      ∀ (V J : Type) [Fintype V] [Nonempty V] [Fintype J]
        (e : J × Bool ≃ V × Fin d), n₀ ≤ Fintype.card V →
      let n := Fintype.card V
      exp (-(n:ℝ)*Draw84.rate d q) * moment118 e q ε 1 ≤ K ∧
      exp (-(n:ℝ)*(2*Draw84.rate d q)) * moment118 e q ε 2 ≤ K := by
  have H := hb.scale
  obtain ⟨δ,hδ,hm⟩ := moments118_fromProfile hq hb
  obtain ⟨A,hA,n₁,h₁⟩ := H.one_model120.bounded
  obtain ⟨B,hB,n₂,h₂⟩ := H.two_model120.bounded
  refine ⟨δ,A+B+1,hδ,by positivity,?_⟩
  intro ε he hεδ
  obtain ⟨n₀,hn⟩ := hm ε he hεδ 0 1 one_pos
  refine ⟨max n₀ (max n₁ n₂),?_⟩
  intro V J _ _ _ e hV
  obtain ⟨hV₀,hV'⟩ := max_le_iff.mp hV
  obtain ⟨hV₁,hV₂⟩ := max_le_iff.mp hV'
  have hx := hn V J e hV₀
  simp only [pow_zero,one_mul] at hx
  dsimp only
  constructor
  · linarith only [(abs_lt.mp hx.1).2,h₁ V J e hV₁,hB]
  linarith only [(abs_lt.mp hx.2).2,h₂ V J e hV₂,hA]

end PaperB.Overlap107

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1600000

theorem first_floor125_fromProfile {d q : ℕ} (hq : 3 ≤ q)
    (hb : ProfileCriterion d q) :
    ∃ δ a : ℝ, 0 < δ ∧ 0 < a ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ → ∃ n₀ : ℕ,
      ∀ (V J : Type) [Fintype V] [Nonempty V] [Fintype J]
        (e : J × Bool ≃ V × Fin d), n₀ ≤ Fintype.card V →
      a ≤ exp (-((Fintype.card V:ℝ)*Draw84.rate d q)) * moment118 e q ε 1 := by
  have H := hb.scale
  obtain ⟨a,ha,n₁,h₁⟩ := H.locals123.1.1
  obtain ⟨δ,hδ,hfirst⟩ := moments118_fromProfile hq hb
  refine ⟨δ,a/2,hδ,half_pos ha,?_⟩
  intro ε he hε
  obtain ⟨n₂,h₂⟩ := hfirst ε he hε 0 (a/2) (half_pos ha)
  refine ⟨max n₁ n₂,?_⟩
  intro V J _ _ _ e hV
  obtain ⟨hV₁,hV₂⟩ := max_le_iff.mp hV
  have hnear := (h₂ V J e hV₂).1
  simp only [pow_zero,one_mul,neg_mul] at hnear
  linarith only [(abs_lt.mp hnear).1,h₁ V J e hV₁]

end PaperB.Overlap107

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1900000

open Filter

theorem small_count125_fromProfile {d q : ℕ} (hq : 3 ≤ q)
    (hb : ProfileCriterion d q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ → data125 d q ε →
      ∀ η : ℝ, 0 < η → ∃ z : ℝ, 0 < z ∧ ∀ᶠ n in evenSizes115 d,
        EnsembleY50.uniform d (fun G : Network (Fin n) =>
          exp (-((n:ℝ)*Draw84.rate d q)) * Y115 q G ≤ z) < η := by
  have H := hb.scale
  obtain ⟨δ,a,hδ,ha,hf⟩ := first_floor125_fromProfile hq hb
  refine ⟨δ,hδ,?_⟩
  intro ε he hε hdata η hη
  obtain ⟨n₀,h₀⟩ := hf ε he hε
  obtain ⟨hB,Y,hg,hP,hQ⟩ := hdata
  have hp : ∀ᶠ n in evenSizes115 d, Law (pairLaw125 d n) :=
    Eventually.of_forall fun n => uniform_law125 _
  obtain ⟨b,hb',hu⟩ := H.condition125 hp hg hB hP hQ
    (mul_pos (exp_pos (-4*(d:ℝ)^2)) hη)
  refine ⟨a*b,mul_pos ha hb',?_⟩
  filter_upwards [even_eventually125 d,evenSizes115.room d,hu,
    (eventually_ge_atTop n₀).filter_mono (evenSizes115.le d)] with n h hn ht hN
  have hi : 0 < n := by have := hn.1; omega
  have : Nonempty (Fin n) := ⟨⟨0,hi⟩⟩
  have hf' := h₀ (Fin n) (Fin (n*d/2)) (deal125 h) (by simpa only [Fintype.card_fin] using hN)
  rw [Fintype.card_fin] at hf'
  apply lt_of_mul_lt_mul_left _ (exp_pos (-4*(d:ℝ)^2)).le
  exact (lower_bridge125 H.params117.2.2.1 h hn.1 ha hb' hf').trans_lt ht

end PaperB.Overlap107

namespace PaperB.Overlap107

open Real Filter

set_option maxHeartbeats 1500000

theorem ratio_bound130_fromProfile {d q : ℕ} (hq : 3 ≤ q)
    (hb : ProfileCriterion d q) :
    ∃ δ C : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ → ∀ᶠ n in evenSizes115 d,
      sq125 (pairLaw125 d n) (normalized125 d q ε n) ≤ C := by
  obtain ⟨δ₁,a,hδ₁,ha,h₁⟩ := first_floor125_fromProfile hq hb
  obtain ⟨δ₂,K,hδ₂,hK,h₂⟩ := moment_upper121_fromProfile hq hb
  refine ⟨min δ₁ δ₂,K/a^2,lt_min hδ₁ hδ₂,?_⟩
  intro ε he hε
  obtain ⟨n₁,hlow⟩ := h₁ ε he (le_min_iff.mp hε).1
  obtain ⟨n₂,hhigh⟩ := h₂ ε he (le_min_iff.mp hε).2
  filter_upwards [even_eventually125 d,
    (eventually_ge_atTop (max 1 (max n₁ n₂))).filter_mono (evenSizes115.le d)] with n hn hn'
  obtain ⟨hpos,hbnd⟩ := max_le_iff.mp hn'
  have : Nonempty (Fin n) := ⟨⟨0,hpos⟩⟩
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hbnd
  have hlo := hlow (Fin n) _ (deal125 hn) (by simpa using hn₁)
  have hup := (hhigh (Fin n) _ (deal125 hn) (by simpa using hn₂)).2
  let z := exp (-((Fintype.card (Fin n):ℝ)*Draw84.rate d q))
  have hz : 0 < z := exp_pos _
  have hz' : z^2 = exp (-(Fintype.card (Fin n):ℝ)*(2*Draw84.rate d q)) := by
    unfold z
    rw [sq,←exp_add]
    congr 1
    ring
  rw [exact_ratio126,ratio126,dite_eq_left hn,
    ←mul_div_mul_left _ _ (pow_pos hz 2).ne',←mul_pow]
  rw [←hz'] at hup
  refine (div_le_div_of_nonneg_right hup (sq_nonneg _)).trans ?_
  exact div_le_div_of_nonneg_left hK.le (pow_pos ha 2) (pow_le_pow_left₀ ha.le hlo 2)

end PaperB.Overlap107

namespace PaperB.Overlap107

open Real Filter

set_option maxHeartbeats 1800000

private theorem compare130 {a b K x y u v η : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hK : 0 < K) (he : 0 < η)
    (hx : b ≤ x) (hy : a ≤ y) (hv : 0 ≤ v) (hv' : v ≤ K)
    (hxy : |x-y| < η) (huv : |u-v| < η) :
    |u/x^2 - v/y^2| ≤ η*(1/b^2 + K/(b*a)*(1/b+1/a)) := by
  have hpx := hb.trans_le hx
  have hpy := ha.trans_le hy
  rw [show u/x^2 - v/y^2 = (u-v)/x^2 - v* (x-y)/(x*y)*(1/x+1/y) by
    field_simp; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_div,abs_of_nonneg (sq_nonneg x),abs_mul,abs_div,abs_mul,
    abs_of_nonneg hv,abs_of_pos (mul_pos hpx hpy),
    abs_of_pos (show 0 < 1/x+1/y by positivity)]
  calc
    _ ≤ η/b^2 + K*η/(b*a)*(1/b+1/a) := by gcongr
    _ = _ := by ring

theorem local_ratio130_fromProfile {d q : ℕ} (hq : 3 ≤ q)
    (hb : ProfileCriterion d q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      Tendsto (fun n => ratio126 d q ε n - local130 d q n) (evenSizes115 d) (nhds 0) := by
  have H := hb.scale
  obtain ⟨a,ha,n₁,h₁⟩ := H.locals123.1.1
  obtain ⟨a',ha',n₂,h₂⟩ := H.locals123.2.1
  obtain ⟨K,hK,n₃,h₃⟩ := H.locals123.2.2
  obtain ⟨δ₁,b,hδ₁,hb',hf⟩ := first_floor125_fromProfile hq hb
  obtain ⟨δ₂,hδ₂,hm⟩ := moments118_fromProfile hq hb
  refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,?_⟩
  intro ε he hε
  obtain ⟨n₄,h₄⟩ := hf ε he (le_min_iff.mp hε).1
  refine Metric.tendsto_nhds.mpr ?_
  intro γ hγ
  let L := 1/b^2 + K/(b*a)*(1/b+1/a)
  have hL : 0 < L := by unfold L; positivity
  let η := γ/2/L
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨n₅,h₅⟩ := hm ε he (le_min_iff.mp hε).2 0 η hη
  filter_upwards [even_eventually125 d,
    (eventually_ge_atTop (1+n₁+n₂+n₃+n₄+n₅)).filter_mono (evenSizes115.le d)] with n hn hn'
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have hl₁ := h₁ (Fin n) _ (deal125 hn) (by rw [Fintype.card_fin]; omega)
  have hl₂ := h₂ (Fin n) _ (deal125 hn) (by rw [Fintype.card_fin]; omega)
  have hl₃ := h₃ (Fin n) _ (deal125 hn) (by rw [Fintype.card_fin]; omega)
  have hl₄ := h₄ (Fin n) _ (deal125 hn) (by rw [Fintype.card_fin]; omega)
  have hl₅ := h₅ (Fin n) _ (deal125 hn) (by rw [Fintype.card_fin]; omega)
  simp only [pow_zero,one_mul,neg_mul] at hl₅
  let z := exp (-((Fintype.card (Fin n):ℝ)*Draw84.rate d q))
  have hz : 0 < z := exp_pos _
  have hz' : z^2 = exp (-((Fintype.card (Fin n):ℝ)*(2*Draw84.rate d q))) := by
    unfold z
    rw [sq,←exp_add]
    congr 1
    ring
  rw [←hz'] at hl₅
  rw [Real.dist_eq,sub_zero,ratio126,dite_eq_left hn,
    ←mul_div_mul_left _ _ (pow_pos hz 2).ne',←mul_pow]
  refine (compare130 ha hb' hK hη hl₄ hl₁ (ha'.le.trans hl₂) hl₃ hl₅.1 hl₅.2).trans_lt ?_
  change γ/2/L*L < γ
  rw [div_mul_cancel₀ _ hL.ne']
  exact half_lt_self hγ

end PaperB.Overlap107

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1900000

open Filter

theorem directed131_fromProfile {d q : ℕ} (hq : 3 ≤ q)
    (hb : ProfileCriterion d q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ → directed130 d q ε := by
  obtain ⟨δ,a,hδ,ha,h⟩ := first_floor125_fromProfile hq hb
  refine ⟨δ,hδ,?_⟩
  intro ε he hε
  obtain ⟨n₀,hfloor⟩ := h ε he hε
  have hf : floor131 d q ε a := by
    filter_upwards [evenSizes115.room d,
      (eventually_ge_atTop n₀).filter_mono (evenSizes115.le d)] with n hn hN
    intro hnd
    have : Nonempty (Fin n) := ⟨⟨0,by have := hn.1; omega⟩⟩
    have hb' := hfloor (Fin n) _ (deal125 hnd) (by simpa using hN)
    simpa only [Fintype.card_fin] using hb'
  have hd : q-1 ≤ d := by have := spare114_fromProfile hq hb; omega
  apply directed_iff131.mpr
  intro k r
  rw [← value_eq131 hq hd]
  exact limit131 hq hd _ ha hf

end PaperB.Overlap107

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1900000

open Filter EnsembleY50

theorem data_of131_fromProfile {d q : ℕ} (hq : 3 ≤ q)
    (hb : ProfileCriterion d q)
    (hu : upper130 d q (local130 d q)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ → data125 d q ε := by
  obtain ⟨δ₁,h₁,h⟩ := directed131_fromProfile hq hb
  obtain ⟨δ₂,h₂,h'⟩ := local_ratio130_fromProfile hq hb
  refine ⟨min δ₁ δ₂,lt_min h₁ h₂,?_⟩
  intro ε he hε
  obtain ⟨he₁,he₂⟩ := le_min_iff.mp hε
  have H := hb.scale
  exact sharp130_wide H H.params117.2.2.1 (pass_upper130 hu (h' ε he he₂)) (h ε he he₁)

theorem small_if131_fromProfile {d q : ℕ} (hq : 3 ≤ q)
    (hb : ProfileCriterion d q)
    (hu : upper130 d q (local130 d q)) :
    ∀ η : ℝ, 0 < η → ∃ z : ℝ, 0 < z ∧ ∀ᶠ n in evenSizes115 d,
      EnsembleY50.uniform d (fun G : Network (Fin n) =>
        exp (-((n:ℝ)*Draw84.rate d q)) * Y115 q G ≤ z) < η := by
  obtain ⟨δ,hδ,h⟩ := small_count125_fromProfile hq hb
  obtain ⟨b,hb',hf⟩ := data_of131_fromProfile hq hb hu
  have hp := lt_min hδ hb'
  exact h _ hp (min_le_left _ _) (hf _ hp (min_le_right _ _))

end PaperB.Overlap107

namespace PaperB.Overlap107
open Real Finset Filter EnsembleY50
set_option maxHeartbeats 1900000
variable {q d : ℕ}

theorem manyFromProfile (hu : ProfileCriterion d q)
    {γ : ℝ} (hγ : 0 < γ) :
    likely137 d (fun n G => exp ((n:ℝ)*(Draw84.rate d q - γ)) < Y115 q G) := by
  have W := hu.scale
  have hq := W.params117.1
  have hd := W.params117.2.2.1
  have hb : Tendsto (fun n => uniform d (fun G : Network (Fin n) =>
      Y115 q G ≤ exp ((n:ℝ)*(Draw84.rate d q - γ)))) (evenSizes115 d) (nhds 0) := by
    refine tendsto_order.mpr ⟨fun a ha =>
      Eventually.of_forall (fun n => ha.trans_le (uniform_nn115 d _)),?_⟩
    intro η hη
    obtain ⟨z,hz,hz'⟩ := small_if131_fromProfile hq hu W.upper135 η hη
    have hdec : Tendsto (fun n : ℕ => exp (-((n:ℝ)*γ))) atTop (nhds 0) :=
      tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const hγ))
    filter_upwards [hz',(hdec.eventually (gt_mem_nhds hz)).filter_mono
      (evenSizes115.le d)] with n hn hx
    refine lt_of_le_of_lt (umono135 d ?_) hn
    intro G hG
    refine (mul_le_mul_of_nonneg_left hG (exp_pos (-((n:ℝ)*Draw84.rate d q))).le).trans ?_
    rw [←exp_add,show -((n:ℝ)*Draw84.rate d q) + n*(Draw84.rate d q - γ) = -(n*γ) by ring]
    exact hx.le
  have ht := (tendsto_const_nhds (x := (1:ℝ))).sub hb
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [graphs_exist138 hd] with n hn
  simp only [←complement135 d _ hn,not_le]

theorem frozenFromProfile (hu : ProfileCriterion d q) :
    likely137 d (fun n G => ∃ f : Fin n → Fin q, frozen115 G f) := by
  apply (manyFromProfile hu zero_lt_one).mono
  refine Eventually.of_forall fun n G hG => ?_
  have hy := (exp_pos _).trans hG
  by_contra! h
  apply hy.ne'
  rw [Y115,Nat.cast_eq_zero,card_eq_zero,eq_empty_iff_forall_notMem]
  exact fun c hc => h c (mem_filter.mp hc).2

end PaperB.Overlap107
#print axioms PaperB.Overlap107.manyFromProfile
#print axioms PaperB.Overlap107.frozenFromProfile
