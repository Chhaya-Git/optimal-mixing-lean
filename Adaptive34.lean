module
public import Round34

@[expose] public section

/-!
# Closing the set of restricted sites

The potential bounds the number of sites that can be added for free.
The argument needs an upper bound on the edge count only up to a cap.
The terminal stage is unrestricted, including in the case of depth one.
-/

open scoped Classical
namespace Flags.Secant.Adaptive.Close

variable {V : Type*} [Fintype V]
variable {J m cap b : ℕ} {e : Finset V → ℕ} {closed : Finset V → Prop}

/-- The allowance b counts all sites added directly up to the current depth. -/
private def admissible (e : Finset V → ℕ) (cap b : ℕ) (W : Finset V) : Prop :=
  W.card ≤ cap ∧ 4 * W.card ≤ e W + 4*b

omit [Fintype V] in
private lemma small (hs : ∀ W : Finset V, W.card ≤ cap → e W ≤ 2 * W.card)
    {W : Finset V} (hW : admissible e cap b W) : W.card ≤ 2*b := by
  have h1 := hs W hW.1
  have h2 := hW.2
  omega

/-- A largest admissible extension must already be closed. -/
private lemma extend (hs : ∀ W : Finset V, W.card ≤ cap → e W ≤ 2 * W.card)
    (hg : ∀ W : Finset V, ¬ closed W → W.card < cap →
      ∃ x ∉ W, e W + 4 ≤ e (insert x W))
    (hb : 2*b < cap) {D : Finset V} (hD : admissible e cap b D) :
    ∃ W : Finset V, D ⊆ W ∧ admissible e cap b W ∧ closed W := by
  let S := Finset.univ.filter fun W : Finset V => D ⊆ W ∧ admissible e cap b W
  have hm (W : Finset V) : W ∈ S ↔ D ⊆ W ∧ admissible e cap b W := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
  have hS : S.Nonempty := ⟨D,(hm D).mpr ⟨Finset.Subset.refl _,hD⟩⟩
  obtain ⟨W,hW,hmax⟩ := S.exists_max_image Finset.card hS
  obtain ⟨hDW,hA⟩ := (hm W).mp hW
  refine ⟨W,hDW,hA,?_⟩
  by_contra hn
  have hlt := lt_of_le_of_lt (small hs hA) hb
  obtain ⟨x,hx,he⟩ := hg W hn hlt
  have hI : insert x W ∈ S := by
    refine (hm _).mpr ⟨hDW.trans (Finset.subset_insert x W),?_⟩
    unfold admissible
    rw [Finset.card_insert_of_notMem hx]
    have hpot := hA.2
    omega
  have hcard := hmax _ hI
  rw [Finset.card_insert_of_notMem hx] at hcard
  omega

omit [Fintype V] in
private lemma add_ball (he : Monotone e)
    (hs : ∀ W : Finset V, W.card ≤ cap → e W ≤ 2 * W.card)
    {W D : Finset V} (hW : admissible e cap b W) (hD : D.card ≤ m)
    (hb : 2*(b+m) < cap) : admissible e cap (b+m) (W ∪ D) := by
  have hsW := small hs hW
  have hpot := hW.2
  have hUnion := Finset.card_union_le W D
  have hmono : e W ≤ e (W ∪ D) := he Finset.subset_union_left
  unfold admissible
  omega

/-- Construct the sets of free sites used in the backward entropy induction.
The removed set is closed only at nonterminal stages. -/
theorem stages (hJ : 0 < J) (hm : 0 < m)
    (he : Monotone e) (h0 : closed ∅)
    (hs : ∀ W : Finset V, W.card ≤ 4*m*(J-1) → e W ≤ 2*W.card)
    (hg : ∀ W : Finset V, ¬ closed W → W.card < 4*m*(J-1) →
      ∃ x ∉ W, e (insert x W) ≥ e W + 4) :
    ∃ stage : ℕ → Finset V → Prop, stage 0 Finset.univ ∧
      (∀ j < J, ∀ U, stage j U → closed Uᶜ ∧ Uᶜ.card ≤ 2*m*j) ∧
      (∀ j < J, ∀ U, stage j U → ∀ D : Finset V, D.card ≤ m → ∃ R ⊆ U \ D, stage (j+1) R) := by
  let stage := fun (j : ℕ) (U : Finset V) =>
    if j < J then closed Uᶜ ∧ admissible e (4*m*(J-1)) (m*j) Uᶜ else True
  refine ⟨stage, ?_, ?_, ?_⟩
  · simp [stage, hJ, h0, admissible]
  · intro j hj U hu
    simp only [stage, ite_eq_left hj] at hu
    exact ⟨hu.1, by rw [Nat.mul_assoc]; exact small hs hu.2⟩
  · intro j hj U hu D hD
    by_cases hn : j+1 < J
    · simp only [stage, ite_eq_left hj] at hu
      have hc : 2 * (m*(j+1)) < 4*m*(J-1) := by
        rw [Nat.mul_assoc 4]
        have hle := Nat.mul_le_mul_left m (Nat.le_sub_one_of_lt hn)
        have hpos : 0 < m*(j+1) := Nat.mul_pos hm (Nat.succ_pos j)
        omega
      have hd : admissible e (4*m*(J-1)) (m*(j+1)) (Uᶜ ∪ D) := by
        rw [Nat.mul_succ] at hc ⊢
        exact add_ball he hs hu.2 hD hc
      obtain ⟨W,hW,hA,hclosed⟩ := extend hs hg hc hd
      refine ⟨Wᶜ, ?_, ?_⟩
      · intro y hy
        have hyW := Finset.mem_compl.mp hy
        rw [Finset.mem_sdiff]
        refine ⟨?_, fun h => hyW (hW (Finset.mem_union_right _ h))⟩
        by_contra h
        exact hyW (hW (Finset.mem_union_left _ (Finset.mem_compl.mpr h)))
      · simpa only [stage, ite_eq_left hn, compl_compl] using And.intro hclosed hA
    · exact ⟨∅,Finset.empty_subset _,by simp [stage, hn]⟩

#print axioms stages
end Flags.Secant.Adaptive.Close


open Real
namespace Flags.Secant.Adaptive
open Chain

variable {Ω T V : Type*} [Fintype Ω] [Fintype V]
variable {p : Ω → ℝ} {X : V → Update Ω T} {N : V → Finset V}
variable {J m : ℕ} {b B c h : ℝ}

/-- Local weights may depend on the test function, even when that
    function is chosen by the extremum argument. They are chosen once
    for the whole ambient measure. -/
def moment (p : Ω → ℝ) (X : V → Update Ω T) (N : V → Finset V)
    (U : Finset V) (m : ℕ) (c h : ℝ) :=
  ∀ f, ∃ w, feasible N U m w ∧
    c * pair p f (gen p X U f) ≤ weighted p X U w f + h * mass p (gen p X U f)

omit [Fintype V] in
theorem step {U : Finset V} {M L M' L' : ℝ}
    (hp : ∀ i, 0 < p i) (ha : localComm p X N)
    (hM : 0 ≤ M') (hde : M = (1+h)*M') (hdL : L'+2 = L+c*M')
    (hc : connectedMass p X U L) (hm : moment p X N U m c h)
    (hb : ∀ D : Finset V, D.card ≤ m → ∃ R ⊆ U \ D, bound p Set.univ (gen p X R) M' L') :
    bound p Set.univ (gen p X U) M L := by
  refine maximum_principle hp (gen_symm p X U) (fun _ _ i hi => (hi trivial).elim)
    (fun f _ hz => kernel_bound p X U hp hc f hz) ?_
  intro f hf
  obtain ⟨w,hw,hcost⟩ := hm f
  obtain ⟨N',hn,hcomm,hgain⟩ := rounded hp ha hw f
  have hr := flow_restrict hp hcomm hM (fun x _ => hb (N' x) (hn x)) f hf.2
  have hfinal := hcost.trans (add_le_add_left hgain _)
  rw [hde]
  rw [hdL] at hr
  linarith only [hr, mul_le_mul_of_nonneg_left hfinal hM]

/-- Sparse closure with fractional neighbourhoods and separate atom and
    component bounds. The final coefficient is the one in (2). -/
theorem fractional (e : Finset V → ℕ) (closed : Finset V → Prop)
    (hp : ∀ i, 0 < p i) (ha : localComm p X N)
    (hJ : 0 < J) (hB : 0 ≤ B) (hb : 0 ≤ b) (hc : 0 < c) (hh : 0 ≤ h)
    (hatom : ∀ i, exp (-B) ≤ p i)
    (hm : 0 < m) (he : Monotone e) (h0 : closed ∅)
    (hs : ∀ W : Finset V, W.card ≤ 4*m*(J-1) → e W ≤ 2*W.card)
    (hg : ∀ W : Finset V, ¬ closed W → W.card < 4*m*(J-1) →
      ∃ x ∉ W, e (insert x W) ≥ e W + 4)
    (hscale : J = 1 ∨ b * (2*m*J) ≤ B)
    (hk : ∀ U : Finset V, closed Uᶜ → Uᶜ.card ≤ 2*m*(J-1) →
      connectedMass p X U (b*Uᶜ.card))
    (hlocal : ∀ U : Finset V, closed Uᶜ → Uᶜ.card ≤ 2*m*(J-1) →
      moment p X N U m c h)
    (hr : ∀ x i, (X x).amp i ^ 2 ≤ 1)
    (f : Ω → ℝ) :
    entropy p f ≤ ((B/J+2)*(1+h*J)/c) * localVariance p X f := by
  obtain ⟨stage,hstart,hsmall,hnext⟩ := Close.stages hJ hm he h0 hs hg
  obtain ⟨M,L,hM,hl,heq,hrec,hinit⟩ := Budget.schedule hJ hB hc hh
  let P := fun (j : ℕ) => ∀ R, stage j R → bound p Set.univ (gen p X R) (M j) (L j)
  have hterm : ∀ i, exp (-(L J)) ≤ p i := fun i =>
    (exp_le_exp.mpr (neg_le_neg heq)).trans (hatom i)
  have base : P J := by
    intro R _ g _
    exact (entropy_of_atom_floor hp hterm g).trans
      (le_add_of_nonneg_left (mul_nonneg (hM J) (gen_nn p X R hp g)))
  have step' : ∀ j < J, 0 ≤ j → P (j+1) → P j := by
    intro j hj _ ih R hR
    obtain ⟨hcl,hsize⟩ := hsmall j hj R hR
    have hcap := hsize.trans (Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt hj))
    obtain ⟨hlo,hm',hl'⟩ := hrec j hj
    have hfloor := connectedMass_mono (hk R hcl hcap)
      ((price hb hJ hscale hj hsize).trans hlo)
    apply step hp ha (hM (j+1)) hm' hl' hfloor (hlocal R hcl hcap)
    intro D hD
    obtain ⟨S,hs',hS⟩ := hnext j hj R hR D hD
    exact ⟨S,hs',ih S hS⟩
  have final := (Nat.decreasingInduction' (motive := P) step' (Nat.zero_le _) base)
    Finset.univ hstart f (fun _ hi => (hi trivial).elim)
  rw [hl,zero_mul,add_zero] at final
  exact final.trans (mul_le_mul hinit (drop_rates hp hr f)
    (gen_nn p X Finset.univ hp f) (by positivity))

open Walk

theorem consequences [Nonempty V] (hsum : ∑ i, p i = 1) (e : Finset V → ℕ) (closed : Finset V → Prop)
    (hp : ∀ i, 0 < p i) (ha : localComm p X N)
    (hJ : 0 < J) (hB : 0 < B) (hb : 0 ≤ b) (hc : 0 < c) (hh : 0 ≤ h)
    (hatom : ∀ i, exp (-B) ≤ p i)
    (hm : 0 < m) (he : Monotone e) (h0 : closed ∅)
    (hs : ∀ W : Finset V, W.card ≤ 4*m*(J-1) → e W ≤ 2*W.card)
    (hg : ∀ W : Finset V, ¬ closed W → W.card < 4*m*(J-1) →
      ∃ x ∉ W, e (insert x W) ≥ e W + 4)
    (hscale : J = 1 ∨ b * (2*m*J) ≤ B)
    (hk : ∀ U : Finset V, closed Uᶜ → Uᶜ.card ≤ 2*m*(J-1) →
      connectedMass p X U (b*Uᶜ.card))
    (hlocal : ∀ U : Finset V, closed Uᶜ → Uᶜ.card ≤ 2*m*(J-1) →
      moment p X N U m c h)
    (hr : ∀ x i, (X x).amp i ^ 2 ≤ 1)
    :
    let C := (B/J+2)*(1+h*J)/c
    (∀ f, entropy p f ≤ C * localVariance p X f) ∧
    (∀ g, (∀ i, 0 ≤ g i) → ent p g ≤ C * ∑ x, tot p ((X x).conditionalEnt p g)) ∧
    (∀ g, (∀ i, 0 ≤ g i) → ∀ t : ℕ, ent p ((Walk.step p X)^[t] g) ≤
       exp (-(t:ℝ)/(C*Fintype.card V)) * ent p g) ∧
    (∀ η : ℝ, 0 < η → ∀ k t : ℕ, C*Fintype.card V*log (B / log (1+η)) ≤ (k:ℝ) →
       k+k ≤ t → ∀ x y, |transition p X t x y / p y - 1| ≤ η) := by
  let C := (B/J+2)*(1+h*J)/c
  have hC : 0 < C := by unfold C; positivity
  have hls := fractional e closed hp ha hJ hB.le hb hc hh hatom hm he h0 hs hg hscale hk hlocal hr
  exact ⟨hls,fun _ h => tensorisation_conditional hp hC.le hls h,
    fun _ h => entropy_decay hp hsum hC hls h,
    fun _ hη _ _ ht hstep => pointwise hp hsum hC hls hB hatom hη ht hstep⟩

#print axioms fractional
#print axioms consequences
end Flags.Secant.Adaptive
