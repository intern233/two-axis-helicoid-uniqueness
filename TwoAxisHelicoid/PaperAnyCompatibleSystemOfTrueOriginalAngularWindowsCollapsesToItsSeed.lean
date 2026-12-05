import TwoAxisHelicoid.PaperActualPolarWindowsCollapseUniformlyInTheirPrescribedOriginalRoundCollar
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace Manifold ContDiff
/-- The collapse applies to any stipulated system of genuine compatible
material sheets, including both systems exchanged by an original half turn. -/
theorem every_compatible_family_of_true_physical_log_windows_has_vanishing_collar_diameter
    (s:PaperSurface){M:Set E3}(hs:s.image=M)(j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3}(normal:IsGeometricUnitNormalField M N){S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (d:OpenPartialHomeomorph M ℂ)(atlas:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (core:IsCompact d.sourceᶜ){C:ℝ}(cp:0<C)(bounded:∀z∈d.target,‖z‖≤C)
    {m u:E3}(mu:‖m‖=1)(P:E3→L[ℝ]ℂ)(iso:∀v,‖fixedNormalProjection m v‖=‖P v‖)
    (tilt:∀κ>0,∀ε>0,∃R>0,∀q:s.carrier,let y:=coordinateToEuclidean (s.position q)
      R≤‖y‖→κ≤‖‖y‖⁻¹ • y-inner ℝ (‖y‖⁻¹ • y) m • m‖→‖N y-m‖<ε ∨ ‖N y+m‖<ε)
    (W:(A:{a:ℝ//0<a})→TrueCenteredAxialLogarithmicWindow s (N ∘ coordinateToEuclidean ∘ s.position) m u P A)
    (compat:∀A B,∀z:ℂ,∀ha:(W A).threshold≤z.re ∧ |z.im|≤(A:ℝ),∀hb:(W B).threshold≤z.re ∧ |z.im|≤(B:ℝ),
      (W A).graph ⟨z,ha⟩=(W B).graph ⟨z,hb⟩):
    ∀A,∀ε>0,∃L:ℝ,∀z w:{z:ℂ|(W A).threshold≤z.re ∧ |z.im|≤(A:ℝ)},
      L≤(z:ℂ).re→(w:ℂ).re=(z:ℂ).re→dist (d (j ((W A).graph z))) (d (j ((W A).graph w)))<ε:=by
  intro A ε ep
  obtain ⟨D,aD,centers⟩:=on_each_sufficiently_wide_original_log_sheet_fixed_disks_have_uniformly_small_collar_image
    s hs j jp normal hS d atlas core cp bounded (u:=u) mu P iso tilt A.2 ep
  let B:{a:ℝ//0<a}:=⟨D,A.2.trans aD⟩
  obtain ⟨L,diameter⟩:=centers (W B)
  refine ⟨L,?_⟩
  intro z w zx same
  let x:ℝ:=(z:ℂ).re
  let v:ℂ:=((z:ℂ).im:ℂ)*I
  let t:ℂ:=((w:ℂ).im:ℂ)*I
  have vz:(x:ℂ)+v=(z:ℂ):=Complex.re_add_im _
  have tw:(x:ℂ)+t=(w:ℂ):=by change (((z:ℂ).re:ℝ):ℂ)+((w:ℂ).im:ℂ)*I=(w:ℂ);rw [←same];exact Complex.re_add_im _
  have vn:‖v‖≤(A:ℝ):=by simpa only [v,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs] using z.2.2
  have tn:‖t‖≤(A:ℝ):=by simpa only [t,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs] using w.2.2
  obtain ⟨hz,hw,diff⟩:=diameter x zx v t vn tn
  have replaceZ:(W B).graph ⟨(x:ℂ)+v,hz⟩=(W A).graph z:=by
    have h:(W B).threshold≤(z:ℂ).re ∧ |(z:ℂ).im|≤(B:ℝ):=vz ▸ hz
    exact (congrArg (W B).graph (Subtype.ext vz)).trans (compat B A z h z.2)
  have replaceW:(W B).graph ⟨(x:ℂ)+t,hw⟩=(W A).graph w:=by
    have h:(W B).threshold≤(w:ℂ).re ∧ |(w:ℂ).im|≤(B:ℝ):=tw ▸ hw
    exact (congrArg (W B).graph (Subtype.ext tw)).trans (compat B A w h w.2)
  rwa [replaceZ,replaceW] at diff
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_compatible_family_of_true_physical_log_windows_has_vanishing_collar_diameter
