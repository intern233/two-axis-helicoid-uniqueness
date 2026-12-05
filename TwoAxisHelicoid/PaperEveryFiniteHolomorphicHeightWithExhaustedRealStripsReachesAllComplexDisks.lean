import TwoAxisHelicoid.PaperBoundedHarmonicTestsWithExhaustedPositiveSuperlevelsHaveZeroUpperIdealBoundaryValues
import TwoAxisHelicoid.PaperHolomorphicZeroBoundaryOnOpenEdges
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Complex Metric Topology InnerProductSpace Bornology Laplacian
open scoped Topology ContDiff ComplexOrder

/-- If all bounded real-height strips of a genuine holomorphic height
admit superharmonic exhaustion at a finite ideal edge, the complex
height cannot missed even one open disk there. This controls both real
coordinates jointly, rather than treating them as independent levels. -/
theorem a_finite_holomorphic_height_with_exhausted_real_strips_reaches_every_complex_disk
    {A:ℝ}(ap:0<A)(H:ℂ→ℂ)
    (an:∀z:ℂ,z.re∈Ioc (0:ℝ) A→z.im∈Icc (-A) A→AnalyticAt ℂ H z)
    (slabs:∀T>0,∃F:ℂ→ℝ,(∀B:ℝ,∃δ>0,∀z:ℂ,z.re∈Ioo (0:ℝ) δ→z.re<A→z.im∈Ioo (-A) A→|(H z).re|<T→B≤F z) ∧
      ∃δ>0,∀z:ℂ,z.re∈Ioo (0:ℝ) δ→z.re<A→z.im∈Ioo (-A) A→|(H z).re|<T→AnalyticAt ℝ F z ∧ (Δ F) z≤0)
    (a:ℂ){k:ℝ}(kp:0<k):
    ∃z:ℂ,z.re∈Ioc (0:ℝ) A ∧ z.im∈Icc (-A) A ∧ ‖H z-a‖<k:=by
  by_contra! missed
  let G:=fun z:ℂ=>(H z-a)⁻¹
  have nz(z:ℂ)(xr:z.re∈Ioc (0:ℝ) A)(yi:z.im∈Icc (-A) A):H z-a≠0:=
    norm_pos_iff.mp (kp.trans_le (missed z xr yi))
  have gan(z:ℂ)(xr:z.re∈Ioc (0:ℝ) A)(yi:z.im∈Icc (-A) A):AnalyticAt ℂ G z:=
    ((an z xr yi).sub analyticAt_const).inv (nz z xr yi)
  have bounded(z:ℂ)(xr:z.re∈Ioc (0:ℝ) A)(yi:z.im∈Icc (-A) A):‖G z‖≤k⁻¹:=by
    rw [show ‖G z‖=‖H z-a‖⁻¹ from norm_inv _]
    exact inv_anti₀ kp (missed z xr yi)
  have test(σ:ℂ)(sg:‖σ‖=1):
      ∀ε>0,∃d>0,∀z:ℂ,0<z.re→z.re<d→|z.im|≤A/2→(σ*G z).re<ε:=by
    let u:=fun z=>(σ*G z).re
    have lower(z:ℂ):u z≤‖G z‖:=by simpa only [norm_mul,sg,one_mul] using Complex.re_le_norm (σ*G z)
    apply bounded_harmonic_tests_with_properly_exhausted_positive_superlevels_vanish_above_at_the_ideal_edge ap u k⁻¹
    · exact fun z xr yi=>(_root_.AnalyticAt.harmonicAt_re ((analyticAt_const (v:=σ)).mul (gan z xr yi)))
    · exact fun z xr yi=>(lower z).trans (bounded z xr yi)
    · intro e ep
      let T:=‖a‖+e⁻¹+1
      obtain ⟨Q,grow,δ,dp,super⟩:=slabs T (by dsimp [T];positivity)
      have cutoff(z:ℂ)(above:e<u z):|(H z).re|<T:=by
        have big:e<‖H z-a‖⁻¹:=(above.trans_le (lower z)).trans_eq (norm_inv _)
        have small:‖H z-a‖<e⁻¹:=lt_of_not_ge fun bad=>by
          have pos:0<‖H z-a‖:=(inv_pos.mpr ep).trans_le bad
          have hi:=inv_anti₀ (inv_pos.mpr ep) bad
          rw [inv_inv] at hi
          exact big.not_ge hi
        have tri:‖H z‖≤‖H z-a‖+‖a‖:=by simpa only [sub_add_cancel] using norm_add_le (H z-a) a
        have c:=Complex.abs_re_le_norm (H z)
        dsimp [T];linarith only [small,tri,c]
      refine ⟨Q,?_,δ,dp,?_⟩
      · intro B
        obtain ⟨x,xp,cap⟩:=grow B
        exact ⟨x,xp,fun z xr za yi above=>cap z xr za yi (cutoff z above)⟩
      · exact fun z xr za yi above=>super z xr za yi (cutoff z above)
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
  exact (inv_ne_zero valid) (vanish x xp xt)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_finite_holomorphic_height_with_exhausted_real_strips_reaches_every_complex_disk
