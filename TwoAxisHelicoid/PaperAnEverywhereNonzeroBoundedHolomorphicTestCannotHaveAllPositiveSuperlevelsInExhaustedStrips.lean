import TwoAxisHelicoid.PaperBoundedHarmonicTestsWithExhaustedPositiveSuperlevelsHaveZeroUpperIdealBoundaryValues
import TwoAxisHelicoid.PaperHolomorphicZeroBoundaryOnOpenEdges
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Complex Metric Topology InnerProductSpace Bornology Laplacian
open scoped Topology ContDiff ComplexOrder

/-- A bounded holomorphic multiplier on a proper finite ideal rectangle
cannot be nonzero everywhere if each positive modulus superlevel is
confined to a bounded strip of an exhausted real harmonic height. -/
theorem an_everywhere_nonzero_bounded_holomorphic_test_cannot_have_all_its_positive_superlevels_in_exhausted_height_strips
    {A:ℝ}(ap:0<A)(H:ℂ→ℂ)
    (slabs:∀T>0,∃F:ℂ→ℝ,(∀B:ℝ,∃δ>0,∀z:ℂ,z.re∈Ioo (0:ℝ) δ→z.re<A→z.im∈Ioo (-A) A→|(H z).re|<T→B≤F z) ∧
      ∃δ>0,∀z:ℂ,z.re∈Ioo (0:ℝ) δ→z.re<A→z.im∈Ioo (-A) A→|(H z).re|<T→AnalyticAt ℝ F z ∧ (Δ F) z≤0)
    (G:ℂ→ℂ)(B:ℝ)
    (gan:∀z:ℂ,z.re∈Ioc (0:ℝ) A→z.im∈Icc (-A) A→AnalyticAt ℂ G z)
    (nz:∀z:ℂ,z.re∈Ioc (0:ℝ) A→z.im∈Icc (-A) A→G z≠0)
    (bounded:∀z:ℂ,z.re∈Ioc (0:ℝ) A→z.im∈Icc (-A) A→‖G z‖≤B)
    (confined:∀e>0,∃T>0,∀z:ℂ,z.re∈Ioc (0:ℝ) A→z.im∈Icc (-A) A→e<‖G z‖→|(H z).re|<T):False:=by
  have test(σ:ℂ)(sg:‖σ‖=1):
      ∀ε>0,∃d>0,∀z:ℂ,0<z.re→z.re<d→|z.im|≤A/2→(σ*G z).re<ε:=by
    let u:=fun z=>(σ*G z).re
    have lower(z:ℂ):u z≤‖G z‖:=by simpa only [norm_mul,sg,one_mul] using Complex.re_le_norm (σ*G z)
    apply bounded_harmonic_tests_with_properly_exhausted_positive_superlevels_vanish_above_at_the_ideal_edge ap u B
    · exact fun z xr yi=>(_root_.AnalyticAt.harmonicAt_re ((analyticAt_const (v:=σ)).mul (gan z xr yi)))
    · exact fun z xr yi=>(lower z).trans (bounded z xr yi)
    · intro e ep
      obtain ⟨T,tp,cutoff⟩:=confined e ep
      obtain ⟨Q,grow,δ,dp,super⟩:=slabs T tp
      refine ⟨Q,?_,δ,dp,?_⟩
      · intro B
        obtain ⟨x,xp,cap⟩:=grow B
        exact ⟨x,xp,fun z xr za yi above=>cap z xr za yi (cutoff z ⟨xr.1,za.le⟩ (Ioo_subset_Icc_self yi) (above.trans_le (lower z)))⟩
      · exact fun z xr za yi above=>super z xr za yi (cutoff z ⟨xr.1,za.le⟩ (Ioo_subset_Icc_self yi) (above.trans_le (lower z)))
  have zero:∀ε:ℝ,0<ε→∃d>0,∀z:ℂ,0<z.re→z.re<d→|z.im|≤A/2→‖G z‖<ε:=by
    intro ε ep
    obtain ⟨b,bp,bnd⟩:=test 1 norm_one (ε/4) (by positivity)
    obtain ⟨c,cp,cnd⟩:=test (-1) (by simp) (ε/4) (by positivity)
    obtain ⟨d,dp,dnd⟩:=test I norm_I (ε/4) (by positivity)
    obtain ⟨f,fp,fnd⟩:=test (-I) (by simp) (ε/4) (by positivity)
    refine ⟨min (min b c) (min d f),lt_min (lt_min bp cp) (lt_min dp fp),?_⟩
    intro z xr near yi
    have bc:=near.trans_le (min_le_left _ _)
    have df:=near.trans_le (min_le_right _ _)
    have ub:=bnd z xr (bc.trans_le (min_le_left _ _)) yi
    have uc:=cnd z xr (bc.trans_le (min_le_right _ _)) yi
    have ud:=dnd z xr (df.trans_le (min_le_left _ _)) yi
    have uf:=fnd z xr (df.trans_le (min_le_right _ _)) yi
    simp only [one_mul,neg_re,mul_re,I_re,I_im,zero_mul,one_mul,zero_sub,neg_mul,neg_neg] at ub uc ud uf
    have br:|(G z).re|<ε/4:=abs_lt.mpr ⟨by linarith only [uc],ub⟩
    have bi:|(G z).im|<ε/4:=abs_lt.mpr ⟨by linarith only [ud],by linarith only [uf]⟩
    linarith only [Complex.norm_le_abs_re_add_abs_im (G z),br,bi,ep]
  obtain ⟨t,tp,ta,vanish⟩:=holomorphic_zero_on_an_open_edge_vanishes_on_an_interior_interval ap
    (fun z xp xu yi=>(gan z ⟨xp,xu.le⟩ (abs_le.mp yi.le)).differentiableAt) zero
  let x:=t/2
  have xp:0<x:=half_pos tp
  have xt:x<t:=half_lt_self tp
  have valid:=nz (x:ℂ) (show ((x:ℂ)).re∈Ioc (0:ℝ) A from ⟨xp,(xt.trans ta).le⟩)
    (show ((x:ℂ)).im∈Icc (-A) A from ⟨(neg_lt_zero.mpr ap).le,ap.le⟩)
  exact valid (vanish x xp xt)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_everywhere_nonzero_bounded_holomorphic_test_cannot_have_all_its_positive_superlevels_in_exhausted_height_strips
