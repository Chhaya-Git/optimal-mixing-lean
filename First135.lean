module
public import Main134

@[expose] public section

/-! The first moment requires only the one-word variational gap. There
is no positivity hypothesis on the rate and no upper bound on the
fixed tolerance used to select balanced colourings. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset Filter SlotsBF50
set_option maxHeartbeats 1900000
variable {d q : ℕ} {ℓ r : ℝ}

def firstPair135 (d q : ℕ) (U : Set (OneData114 d q)) (n : ℕ) :=
  if h : Even (n*d) then exp (-((n:ℝ)*Draw84.rate d q)) *
    pairMean115 (deal125 h) (singleSet115 (Fin n) d q U) else 0

theorem single_diff135 {V J : Type} [Fintype V] (e : J × Bool ≃ V × Fin d)
    (U : Set (OneData114 d q)) :
    0 ≤ pairMean115 e (singleSet115 V d q Set.univ) - pairMean115 e (singleSet115 V d q U) ∧
    pairMean115 e (singleSet115 V d q Set.univ) - pairMean115 e (singleSet115 V d q U) ≤
      pairMean115 e (singleSet115 V d q Uᶜ) := by
  apply diff118
  · intro f hf
    simp only [singleSet115,mem_filter,mem_univ,Set.mem_univ,true_and,and_true] at hf ⊢
    exact hf.1
  intro f hf hn
  simp only [singleSet115,mem_filter,mem_univ,Set.mem_univ,Set.mem_compl_iff,true_and,and_true]
    at hf hn ⊢
  exact ⟨hf,fun h => hn ⟨hf,h⟩⟩

theorem Scale.first_window135 (H : Scale d q ℓ r) :
    ∀ᶠ n : ℕ in atTop, ∀ Z ∈ oneFeasible114 d q, Z ∉ oneBall117 d q (window117 n) →
      onePhi114 Z.1 Z.2 ≤ Draw84.rate d q - mOne117 q/10*(window117 n)^2 := by
  obtain ⟨hq,hd,hp,ho,_⟩ := H.params117
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hp
  obtain ⟨hu,hc⟩ := one_ball117 hq hd (radius_pos117 hd' ho)
  obtain ⟨δ,hδ,h₁⟩ := one_gap114 hq hd hu hc
  have hh := (window_tendsto117.pow 2).const_mul (mOne117 q/10)
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at hh
  filter_upwards [hh.eventually (ge_mem_nhds hδ)] with n hn
  intro Z hz ho'
  by_cases h : Z ∈ oneBall117 d q (radius117 d (mOne117 q))
  · exact (H.quadratic_one117 hz h).trans (sub_le_sub_left
      (mul_le_mul_of_nonneg_left (energy_far117 (window_nn117 n) ho') (by positivity)) _)
  exact (h₁ Z hz h).trans (sub_le_sub_left hn _)

theorem Scale.first_all135 (H : Scale d q ℓ r) :
    Tendsto (firstPair135 d q Set.univ) (evenSizes115 d) (nhds (first134 d q)) := by
  obtain ⟨hq,hd,hp,ho,_⟩ := H.params117
  let F := fun n => localMean118 (Fin n) (Fin (n*d/2)) oneN117 (mOne117 q) (oneμ118 d q)
  have ht : Tendsto F (evenSizes115 d) (nhds (first134 d q)) :=
    H.one_model120.local134 (one_peaks118 hq H.params134.2) (one_damped119 hq H.params134.2)
  suffices hh : Tendsto (fun n => firstPair135 d q Set.univ n - F n)
      (evenSizes115 d) (nhds 0) by
    simpa only [sub_add_cancel,zero_add] using hh.add ht
  refine Metric.tendsto_nhds.mpr ?_
  intro η hη
  filter_upwards [even_eventually125 d, (eventually_ge_atTop 1).filter_mono (evenSizes115.le d),
    H.first_window135.filter_mono (evenSizes115.le d),
    (window_small117 q d 0 ho hη).filter_mono (evenSizes115.le d)] with n he hn hw hu
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let U := oneBall117 d q (window117 n)
  have h := single_diff135 (deal125 he) U
  have ha := single_count115 (deal125 he) hp (U:=Uᶜ) hw
  rw [Fintype.card_fin, ←pairMean_eq115] at ha
  have hb : F n = exp (-((n:ℝ)*Draw84.rate d q)) *
      pairMean115 (deal125 he) (singleSet115 (Fin n) d q U) := by
    rw [single_central118 _ hp]
    simpa only [Fintype.card_fin,neg_mul] using (scaled_one118 (deal125 he) hq hd).symm
  rw [Real.dist_eq, sub_zero, firstPair135, dite_eq_left he, hb,
    ←mul_sub,abs_mul,abs_of_pos (exp_pos _),abs_of_nonneg h.1]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (h.2.trans ha) (exp_pos _).le)
  simpa only [pow_zero,one_mul,neg_mul] using hu (Draw84.rate d q)

theorem Scale.first_open135 (H : Scale d q ℓ r) {U : Set (OneData114 d q)}
    (hu : IsOpen U) (ho : (oneFlat114 q,oneWord114 d) ∈ U) :
    Tendsto (firstPair135 d q U) (evenSizes115 d) (nhds (first134 d q)) := by
  obtain ⟨hq,hd,_⟩ := H.params117
  suffices hh : Tendsto (fun n => firstPair135 d q Set.univ n - firstPair135 d q U n)
      (evenSizes115 d) (nhds 0) by
    simpa only [sub_sub_cancel, sub_zero] using H.first_all135.sub hh
  refine Metric.tendsto_nhds.mpr ?_
  intro η hη
  obtain ⟨n₀,h₀⟩ := outside131 hq hd hu ho 0 η hη
  filter_upwards [even_eventually125 d, (eventually_ge_atTop (n₀+1)).filter_mono
    (evenSizes115.le d)] with n he hn
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have ha := h₀ (Fin n) _ (deal125 he) (by rw [Fintype.card_fin]; omega)
  rw [Fintype.card_fin, pow_zero, one_mul, ← pairMean_eq115] at ha
  have h := single_diff135 (deal125 he) U
  rw [Real.dist_eq, sub_zero, firstPair135, firstPair135, dite_eq_left he, dite_eq_left he,
    ← mul_sub,abs_mul,abs_of_pos (exp_pos _),abs_of_nonneg h.1]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h.2 (exp_pos _).le) ha

theorem balanced_first135 {V J : Type} [Fintype V] (e : J × Bool ≃ V × Fin d) (q : ℕ) (ε : ℝ) :
    pairMean115 e (singleSet115 V d q (balancedOne118 d q ε)) = moment118 e q ε 1 := by
  rw [first_moment118]
  simp only [moment118,pow_one]

theorem Scale.first_balanced135 (H : Scale d q ℓ r) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => if h : Even (n*d) then exp (-((n:ℝ)*Draw84.rate d q)) *
        moment118 (deal125 h) q ε 1 else 0)
      (evenSizes115 d) (nhds (first134 d q)) := by
  have hu : IsOpen (balancedOne118 d q ε) := by
    simp only [balancedOne118,Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun _ => isOpen_lt (by fun_prop) continuous_const
  have ho : (oneFlat114 q,oneWord114 d) ∈ balancedOne118 d q ε := by
    intro i
    simpa only [oneFlat114,sub_self,abs_zero] using he
  refine (H.first_open135 hu ho).congr' ?_
  filter_upwards [even_eventually125 d] with n hn
  rw [firstPair135,dite_eq_left hn,dite_eq_left hn,balanced_first135]

variable {V : Type} [Fintype V] {m : ℕ}

def fullCount135 (e : Deals V d m) (σ : Equiv.Perm (V × Fin d)) (q : ℕ) : ℝ :=
  (univ.filter fun c : V → Fin q => valid124 c (source (e.trans σ))).card

theorem full_eq135 (e : Deals V d m) (σ : Equiv.Perm (V × Fin d)) (q : ℕ)
    (hs : EdgeBL50.Simple (source (e.trans σ)) univ) :
    fullCount135 e σ q = Y115 q (GraphBM50.network (source (e.trans σ))) := by
  rw [fullCount135,Y115]
  congr 2
  ext c
  simp only [mem_filter,valid_iff124,frozen_iff115 e σ hs]

theorem balanced_le_full135 (e : Deals V d m) (σ : Equiv.Perm (V × Fin d)) (q : ℕ) (ε : ℝ) :
    balancedCount118 e σ q ε ≤ fullCount135 e σ q := by
  unfold balancedCount118 fullCount135
  apply Nat.cast_le.mpr
  apply card_le_card
  intro c hc
  simp only [mem_filter,member124] at hc ⊢
  exact ⟨hc.1,hc.2.1⟩

theorem full_first135 (e : Deals V d m) (q : ℕ) :
    pairMean115 e (singleSet115 V d q Set.univ) =
      (∑ σ, fullCount135 e σ q) / Fintype.card (Equiv.Perm (V × Fin d)) := by
  rw [pairMean115]
  congr 1
  refine sum_congr rfl fun σ _ => ?_
  unfold fullCount135
  congr 2
  ext c
  simp only [mem_filter,singleSet115,mem_univ,Set.mem_univ,true_and,and_true,valid_iff124]

theorem Scale.first_full135 (H : Scale d q ℓ r) :
    Tendsto (fun n => if h : Even (n*d) then exp (-((n:ℝ)*Draw84.rate d q)) *
      ((∑ σ, fullCount135 (deal125 h) σ q) / Fintype.card (space125 d n)) else 0)
      (evenSizes115 d) (nhds (first134 d q)) := by
  refine H.first_all135.congr' ?_
  filter_upwards [even_eventually125 d] with n he
  rw [firstPair135,dite_eq_left he,dite_eq_left he,full_first135]
  congr 4 <;> exact Subsingleton.elim _ _

/-- The discarded first moment stays negligible under arbitrary restrictions,
for example the event that the pairing is simple. -/
theorem Scale.selected_gap135 (H : Scale d q ℓ r) {ε : ℝ} (he : 0 < ε)
    (A : ∀ n, space125 d n → Prop) :
    Tendsto (fun n => if h : Even (n*d) then exp (-((n:ℝ)*Draw84.rate d q)) *
      (∑ σ, if A n σ then pairLaw125 d n σ *
        (fullCount135 (deal125 h) σ q - balancedCount118 (deal125 h) σ q ε) else 0) else 0)
      (evenSizes115 d) (nhds 0) := by
  have ht := H.first_full135.sub (H.first_balanced135 he)
  rw [sub_self] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [even_eventually125 d] with n hn
    rw [dite_eq_left hn]
    refine mul_nonneg (exp_pos _).le (sum_nonneg fun σ _ => ite_nonneg ?_ le_rfl)
    exact mul_nonneg (by unfold pairLaw125 uniformWeight125; positivity)
      (sub_nonneg.mpr (balanced_le_full135 _ _ _ _))
  filter_upwards [even_eventually125 d] with n hn
  rw [dite_eq_left hn,dite_eq_left hn,dite_eq_left hn,←mul_sub]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  have hm : moment118 (deal125 hn) q ε 1 =
      (∑ σ, balancedCount118 (deal125 hn) σ q ε) / Fintype.card (space125 d n) := by
    simp only [moment118,pow_one]
    congr 3 <;> exact Subsingleton.elim _ _
  rw [hm,←sub_div,←sum_sub_distrib,sum_div]
  refine sum_le_sum fun σ _ => ?_
  simp only [pairLaw125,uniformWeight125,one_div,←div_eq_inv_mul]
  split
  · exact le_rfl
  exact div_nonneg (sub_nonneg.mpr (balanced_le_full135 _ _ _ _)) (Nat.cast_nonneg _)

theorem Scale.simple_gap135 (H : Scale d q ℓ r) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => if h : Even (n*d) then exp (-((n:ℝ)*Draw84.rate d q)) *
      (∑ σ, if simple125 d n σ then pairLaw125 d n σ *
        (Y115 q (GraphBM50.network (source ((deal125 h).trans σ))) -
         Z115 q ε (GraphBM50.network (source ((deal125 h).trans σ)))) else 0) else 0)
      (evenSizes115 d) (nhds 0) := by
  refine (H.selected_gap135 he (simple125 d)).congr' ?_
  filter_upwards [even_eventually125 d] with n hn
  rw [dite_eq_left hn,dite_eq_left hn]
  apply congrArg (fun x => exp (-((n:ℝ)*Draw84.rate d q)) * x)
  refine sum_congr rfl fun σ _ => ?_
  by_cases hs : simple125 d n σ
  · rw [ite_eq_left hs,ite_eq_left hs]
    rw [simple125,dite_eq_left hn] at hs
    have hc := clean_eq124 (deal125 hn) σ q ε hs
    rw [cleanCount124,ite_eq_left hs] at hc
    rw [full_eq135 _ _ _ hs,hc]
  rw [ite_eq_right hs,ite_eq_right hs]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.single_diff135
#print axioms PaperB.Overlap107.Scale.first_window135
#print axioms PaperB.Overlap107.Scale.first_all135
#print axioms PaperB.Overlap107.Scale.first_open135
#print axioms PaperB.Overlap107.balanced_first135
#print axioms PaperB.Overlap107.Scale.first_balanced135
#print axioms PaperB.Overlap107.full_eq135
#print axioms PaperB.Overlap107.balanced_le_full135
#print axioms PaperB.Overlap107.full_first135
#print axioms PaperB.Overlap107.Scale.first_full135
#print axioms PaperB.Overlap107.Scale.selected_gap135
#print axioms PaperB.Overlap107.Scale.simple_gap135
