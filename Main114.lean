module
public import Gap114
public import FirstUniform114
public import OneCompact114

@[expose] public section

/-! The two variational problems, with one common tolerance on every
colour proportion. The neighbourhoods can be arbitrarily small. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}


theorem one_gap114 (hq : 3 ≤ q) (hd : q-1 ≤ d)
    {U : Set (OneData114 d q)} (hu : IsOpen U)
    (hc : (oneFlat114 q,oneWord114 d) ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Z ∈ oneFeasible114 d q, Z ∉ U →
      onePhi114 Z.1 Z.2 ≤ Draw84.rate d q - δ := by
  have hh : ∀ Z ∈ oneFeasible114 d q, Z ∉ U → (0:ℝ) ≤ 0 →
      onePhi114 Z.1 Z.2 < Draw84.rate d q := by
    intro Z hz ho _
    obtain ⟨he,hr⟩ := (one_from_feasible114 hq hd hz).rate114
    refine lt_of_le_of_ne he fun heq => ?_
    obtain ⟨hx,hp⟩ := hr heq
    have e : Z = (oneFlat114 q,oneWord114 d) := Prod.ext (funext hx) hp
    exact ho (e.symm ▸ hc)
  obtain ⟨ε,hε,hg⟩ := compact_gap114 (g:=fun _ => 0) one_feasible_compact114 hu
    one_phi_cont114 continuous_const hh
  exact ⟨ε,hε,fun Z hz ho => hg Z hz ho hε⟩

def near114 (x : Fin q → Fin q → ℝ) (ε : ℝ) :=
  (∀ i, |(∑ j, x i j) - 1/(q:ℝ)| ≤ ε) ∧
  (∀ j, |(∑ i, x i j) - 1/(q:ℝ)| ≤ ε)

theorem near114.bound {ε : ℝ} (h : near114 x ε) :
    dev114 x ≤ 2*q*ε := by
  have h₁ := sum_le_sum (s:=univ) fun i _ => h.1 i
  have h₂ := sum_le_sum (s:=univ) fun j _ => h.2 j
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h₁ h₂
  unfold dev114
  linarith only [h₁,h₂]

theorem spare114 (hq : 3 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10) :
    q+1 ≤ d := by
  have H := scale_of_band hq hl rfl rfl hb
  have h : (q:ℝ)+1 ≤ d := by linarith only [H.dp,H.many]
  exact_mod_cast h

theorem both_gaps114 (hq : 3 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q)
    {U : Set (OneData114 d q)} (hu : IsOpen U)
    (hc : (oneFlat114 q,oneWord114 d) ∈ U)
    {V : Set (Data114 d q)} (hv : IsOpen V)
    (hp : (flat114 q,productWord114 d) ∈ V) :
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧
      (∀ Z ∈ oneFeasible114 d q, Z ∉ U → onePhi114 Z.1 Z.2 ≤ Draw84.rate d q - δ) ∧
      (∀ Z ∈ feasible114 d q, Z ∉ V → near114 Z.1 ε →
        phi Z.1 Z.2 ≤ 2*Draw84.rate d q - δ) := by
  have hd := spare114 hq hl hb
  obtain ⟨u,hu',huu⟩ := one_gap114 hq (by omega) hu hc
  obtain ⟨v,hv',hvv⟩ := pair_gap114 hq (by omega) hl hb hs hv hp
  have qp : (0:ℝ) < q := Nat.cast_pos.mpr (by omega)
  refine ⟨v/(4*q), min u v,by positivity,lt_min hu' hv',?_,?_⟩
  · exact fun Z hz ho => (huu Z hz ho).trans (sub_le_sub_left (min_le_left _ _) _)
  intro Z hz ho hn
  have ht : dev114 Z.1 < v := by
    refine hn.bound.trans_lt ?_
    rw [show 2*(q:ℝ)*(v/(4*q)) = v/2 by field_simp; norm_num]
    linarith only [hv']
  exact (hvv Z hz ho ht).trans (sub_le_sub_left (min_le_right _ _) _)

theorem Profile.max_iff114 (D : Profile x P) (hl : 10^36 ≤ log (d:ℝ))
    (hb : |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q) :
    phi x P = 2*Draw84.rate d q ↔ x = flat114 q ∧ P = productWord114 d := by
  constructor
  · intro he
    have h := ((D.rate113 hl hb hs).2 he).data114
    exact Prod.mk.inj h
  rintro ⟨rfl,rfl⟩
  have := spare114 D.bal.large hl hb
  exact product_phi114 D.bal.large (by omega)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Profile.max_iff114
#print axioms PaperB.Overlap107.one_gap114
#print axioms PaperB.Overlap107.near114.bound
#print axioms PaperB.Overlap107.spare114
#print axioms PaperB.Overlap107.both_gaps114
