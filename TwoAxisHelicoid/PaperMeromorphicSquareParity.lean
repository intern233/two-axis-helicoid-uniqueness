import TwoAxisHelicoid.PaperAllMultiplierSections
import TwoAxisHelicoid.PaperTorusArfSections
import TwoAxisHelicoid.EllipticSimplePole
import TwoAxisHelicoid.EvenMeromorphicDoublePole
import TwoAxisHelicoid.LatticePoleSets
import Mathlib.Analysis.Meromorphic.NormalForm

/-! Literal meromorphic-square tests for all multiplier characters. The
meromorphic function is allowed arbitrary values at isolated singularities;
normalization and its automorphy are proved rather than assumed. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1800000

private theorem add_tendsto_nhdsNE (z a : ℂ) :
    Tendsto (fun w : ℂ => w+a) (𝓝[≠] z) (𝓝[≠] (z+a)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · exact (continuous_add_const a).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with w hw
    simpa only [mem_compl_iff,mem_singleton_iff,add_left_inj] using hw

theorem meromorphicNF_normalize_multiplier (L : PeriodPair) (χ : L.lattice →+ ZMod 2)
    {f : ℂ → ℂ} (hf : MeromorphicOn f univ)
    (hp : ∀ z (ν : L.lattice),f (z+ν)=paritySign (χ ν)*f z) :
    ∀ z (ν : L.lattice),toMeromorphicNFOn f univ (z+ν)=
      paritySign (χ ν)*toMeromorphicNFOn f univ z := by
  let F := toMeromorphicNFOn f univ
  have hn : ∀ z,MeromorphicNFAt F z := fun z => meromorphicNFOn_toMeromorphicNFOn f univ (mem_univ z)
  intro z ν
  have hs : paritySign (χ ν)≠0 := by
    rcases zmod_two_cases (χ ν) with h | h <;> simp [h,paritySign_zero,paritySign_one]
  have hleft : MeromorphicNFAt (fun w => F (w+ν)) z :=
    meromorphicNFAt_comp_add_const_iff_meromorphicNFAt.mpr (hn (z+ν))
  have hright : MeromorphicNFAt (fun w => paritySign (χ ν)*F w) z := by
    simpa only [Pi.smul_def,smul_eq_mul] using
      (meromorphicNFAt_const_smul_iff_meromorphicNFAt hs).mpr (hn z)
  have he : (fun w => F (w+ν))=ᶠ[𝓝[≠] z] fun w => paritySign (χ ν)*F w := by
    filter_upwards [(add_tendsto_nhdsNE z ν).eventually
      (hf.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ (z+ν))),
      hf.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ z)] with w hw hw'
    dsimp only [F]
    rw [hw,hw',hp]
  exact ((hleft.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hright).mp he).self_of_nhds

theorem meromorphicNF_square_analytic {f g : ℂ → ℂ} {z : ℂ}
    (hf : MeromorphicNFAt f z) (hg : AnalyticAt ℂ g z)
    (he : (fun w => f w^2)=ᶠ[𝓝[≠] z] g) : AnalyticAt ℂ f z := by
  apply hf.meromorphicOrderAt_nonneg_iff_analyticAt.mp
  have hp := meromorphicOrderAt_mul hf.meromorphicAt hf.meromorphicAt
  rw [← pow_two] at hp
  have ho := hg.meromorphicOrderAt_nonneg
  rw [← meromorphicOrderAt_congr he] at ho
  change 0≤meromorphicOrderAt (f^2) z at ho
  rw [hp] at ho
  cases h : meromorphicOrderAt f z with
  | top => simp
  | coe k =>
    rw [h] at ho
    have hk : 0≤k+k := by simpa only [← WithTop.coe_add,← WithTop.coe_zero,WithTop.coe_le_coe] using ho
    exact_mod_cast (show (0:ℤ)≤k by omega)

private theorem lattice_ne_eventually (L : PeriodPair) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z,w∉L.lattice := by
  filter_upwards [nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds z),
    self_mem_nhdsWithin] with w hw hwz
  exact fun h => hw ⟨h,hwz⟩

theorem meromorphic_multiplier_square_one_character (L : PeriodPair) (χ : L.lattice →+ ZMod 2)
    {f : ℂ → ℂ} (hf : MeromorphicOn f univ)
    (hp : ∀ z (ν : L.lattice),f (z+ν)=paritySign (χ ν)*f z)
    (hsq : ∀ z∉L.lattice,f z^2=1) : χ=0 := by
  let F := toMeromorphicNFOn f univ
  have hn : ∀ z,MeromorphicNFAt F z := fun z => meromorphicNFOn_toMeromorphicNFOn f univ (mem_univ z)
  have he (z : ℂ) : (fun w => F w^2)=ᶠ[𝓝[≠] z] fun _ => (1:ℂ) := by
    filter_upwards [hf.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ z),
      lattice_ne_eventually L z] with w hw hwn
    exact (congrArg (fun a : ℂ => a^2) hw).trans (hsq w hwn)
  have ha : ∀ z,AnalyticAt ℂ F z := fun z => meromorphicNF_square_analytic (hn z) analyticAt_const (he z)
  have hF := meromorphicNF_normalize_multiplier L χ hf hp
  let S : holomorphicMultiplierSections L χ :=
    ⟨multiplierSectionFromScalar L χ F hF,by
      change Differentiable ℂ (multiplierSectionPlane L χ _)
      rw [multiplierSectionFromScalar_plane]
      exact fun z => (ha z).differentiableAt⟩
  have h1 : F 0^2=1 :=
    (((ha 0).pow 2).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE continuousAt_const).mp (he 0)
      |>.self_of_nhds
  by_contra hc
  have hz := holomorphicMultiplierSection_zero_of_character_ne_zero L χ hc S
  have hs0 := congrArg (fun s : holomorphicMultiplierSections L χ => multiplierSectionPlane L χ s.1 0) hz
  have : F 0=0 := by
    change multiplierSectionPlane L χ (multiplierSectionFromScalar L χ F hF) 0=0 at hs0
    simpa only [multiplierSectionFromScalar_plane] using hs0
  rw [this] at h1
  norm_num at h1

private theorem simple_pole_principal_part {f : ℂ → ℂ} (hf : MeromorphicAt f 0)
    (ho : meromorphicOrderAt f 0=(-1:ℤ)) :
    ∃ (A : ℂ) (g : ℂ → ℂ),A≠0 ∧ AnalyticAt ℂ g 0 ∧
      ∀ᶠ z in 𝓝 (0:ℂ),z≠0 → f z=A/z+g z := by
  obtain ⟨u,hu,hu0,hfac⟩ := (meromorphicOrderAt_eq_int_iff hf).mp ho
  refine ⟨u 0,dslope u 0,hu0,analyticAt_dslope_center hu,?_⟩
  have h : ∀ᶠ z in 𝓝[≠] (0:ℂ),f z=u 0/z+dslope u 0 z := by
    filter_upwards [hfac,self_mem_nhdsWithin] with z hz hzn
    have hzne : z≠0 := hzn
    have huq := sub_smul_dslope u 0 z
    simp only [sub_zero,smul_eq_mul] at huq
    simp only [sub_zero,zpow_neg_one,smul_eq_mul] at hz
    rw [hz]
    field_simp [hzne]
    linear_combination -huq
  simpa only [eventually_nhdsWithin_iff,mem_compl_iff,mem_singleton_iff] using h

private theorem wp_sub_order_origin (L : PeriodPair) (c : ℂ) :
    meromorphicOrderAt (fun z => L.weierstrassP z-c) 0=(-2:ℤ) := by
  have hp := L.order_weierstrassP 0 L.lattice.zero_mem
  have hlt : meromorphicOrderAt L.weierstrassP 0 <
      meromorphicOrderAt (fun _ : ℂ => -c) 0 := by
    apply lt_of_lt_of_le _ analyticAt_const.meromorphicOrderAt_nonneg
    rw [hp]
    exact WithTop.coe_lt_coe.mpr (by decide : (-2:ℤ)<0)
  have hs := meromorphicOrderAt_add_eq_left_of_lt
    (show MeromorphicAt (fun _ : ℂ => -c) 0 from analyticAt_const.meromorphicAt) hlt
  exact hs.trans hp

theorem meromorphic_multiplier_wp_square_character_ne_zero (L : PeriodPair)
    (χ : L.lattice →+ ZMod 2) (c : ℂ) {f : ℂ → ℂ}
    (hf : MeromorphicOn f univ)
    (hp : ∀ z (ν : L.lattice),f (z+ν)=paritySign (χ ν)*f z)
    (hsq : ∀ z∉L.lattice,f z^2=L.weierstrassP z-c) : χ≠0 := by
  intro hzχ
  let F := toMeromorphicNFOn f univ
  have hn : ∀ z,MeromorphicNFAt F z := fun z => meromorphicNFOn_toMeromorphicNFOn f univ (mem_univ z)
  have he (z : ℂ) : (fun w => F w^2)=ᶠ[𝓝[≠] z] fun w => L.weierstrassP w-c := by
    filter_upwards [hf.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ z),
      lattice_ne_eventually L z] with w hw hwn
    exact (congrArg (fun a : ℂ => a^2) hw).trans (hsq w hwn)
  have ha : AnalyticOnNhd ℂ F (L.lattice : Set ℂ)ᶜ := fun z hzn =>
    meromorphicNF_square_analytic (hn z) ((L.analyticOnNhd_weierstrassP z hzn).sub analyticAt_const) (he z)
  have hper : ∀ z ν,ν∈L.lattice → F (z+ν)=F z := by
    intro z ν hν
    have h := meromorphicNF_normalize_multiplier L χ hf hp z ⟨ν,hν⟩
    simpa only [hzχ,AddMonoidHom.zero_apply,paritySign_zero,one_mul] using h
  have hsqorder : meromorphicOrderAt (F^2) 0=(-2:ℤ) :=
    (meromorphicOrderAt_congr (he 0)).trans (wp_sub_order_origin L c)
  have hmul := meromorphicOrderAt_mul (hn 0).meromorphicAt (hn 0).meromorphicAt
  rw [← pow_two] at hmul
  rw [hmul] at hsqorder
  have horder : meromorphicOrderAt F 0=(-1:ℤ) := by
    cases h : meromorphicOrderAt F 0 with
    | top =>
      have hh : (⊤:WithTop ℤ)=((-2:ℤ):WithTop ℤ) := by simpa only [h,top_add] using hsqorder
      exact False.elim (WithTop.top_ne_coe hh)
    | coe k =>
      rw [h] at hsqorder
      have hk : k+k= -2 := by
        exact WithTop.coe_injective (by simpa only [WithTop.coe_add] using hsqorder)
      have hk' : k= -1 := by omega
      rw [hk']
  obtain ⟨A,g,hA,hg,hloc⟩ := simple_pole_principal_part (hn 0).meromorphicAt horder
  exact hA (elliptic_single_simple_pole_coefficient_zero L ha hper hg hloc)

theorem meromorphic_multiplier_square_one_arf (L : PeriodPair) (χ : L.lattice →+ ZMod 2)
    {f : ℂ → ℂ} (hf : MeromorphicOn f univ)
    (hp : ∀ z (ν : L.lattice),f (z+ν)=paritySign (χ ν)*f z)
    (hsq : ∀ z∉L.lattice,f z^2=1) : torusHomologySpinArf L χ= -1 := by
  rw [torusHomologySpinArf_eq_character,
    ite_eq_left (meromorphic_multiplier_square_one_character L χ hf hp hsq)]

theorem meromorphic_multiplier_wp_square_arf (L : PeriodPair) (χ : L.lattice →+ ZMod 2)
    (c : ℂ) {f : ℂ → ℂ} (hf : MeromorphicOn f univ)
    (hp : ∀ z (ν : L.lattice),f (z+ν)=paritySign (χ ν)*f z)
    (hsq : ∀ z∉L.lattice,f z^2=L.weierstrassP z-c) : torusHomologySpinArf L χ=1 := by
  rw [torusHomologySpinArf_eq_character,
    ite_eq_right (meromorphic_multiplier_wp_square_character_ne_zero L χ c hf hp hsq)]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.meromorphicNF_normalize_multiplier
#print axioms TwoAxisHelicoid.Paper.meromorphic_multiplier_square_one_character

#print axioms TwoAxisHelicoid.Paper.meromorphic_multiplier_wp_square_character_ne_zero
#print axioms TwoAxisHelicoid.Paper.meromorphic_multiplier_wp_square_arf
