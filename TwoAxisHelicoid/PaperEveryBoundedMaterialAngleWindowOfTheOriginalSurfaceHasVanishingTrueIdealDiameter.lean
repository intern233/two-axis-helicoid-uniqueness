import TwoAxisHelicoid.PaperActualPolarWindowsCollapseUniformlyInTheirPrescribedOriginalRoundCollar
import TwoAxisHelicoid.PaperNonfillableOriginalSurfacesLiftEveryFixedEquatorialPathFromAllMaterialSheets
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace ContDiff Manifold
/-- For the same original axis and the same compatible family of physical
material sheets, all bounded angular cross-sections have diameter tending
to zero in the prescribed conformal end parameter. In particular each
such sheet shares the ideal behavior of its actual straight seed ray. -/
theorem the_nonfillable_original_two_axis_surface_has_one_true_sheet_whose_bounded_angular_windows_have_vanishing_collar_diameter
    (s:PaperSurface){M:Set E3}(hs:s.image=M)(j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3}(normal:IsGeometricUnitNormalField M N){S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    (d:OpenPartialHomeomorph M ℂ)(atlas:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (core:IsCompact d.sourceᶜ){C:ℝ}(cp:0<C)(bounded:∀z∈d.target,‖z‖≤C):
    let X:=coordinateToEuclidean ∘ s.position
    ∃(m u:E3)(P:E3→L[ℝ]ℂ),(m=e1 ∨ m=e3) ∧ P u=1 ∧ inner ℝ m u=0 ∧
      (∀v,‖fixedNormalProjection m v‖=‖P v‖) ∧
      ∃W:(A:{a:ℝ//0<a})→TrueCenteredAxialLogarithmicWindow s (N ∘ X) m u P A,
        (∀A B,∀z:ℂ,∀ha:(W A).threshold≤z.re ∧ |z.im|≤(A:ℝ),∀hb:(W B).threshold≤z.re ∧ |z.im|≤(B:ℝ),
          (W A).graph ⟨z,ha⟩=(W B).graph ⟨z,hb⟩) ∧
        ∀A,∀ε>0,∃L:ℝ,∀z w:{z:ℂ|(W A).threshold≤z.re ∧ |z.im|≤(A:ℝ)},
          L≤(z:ℂ).re→(w:ℂ).re=(z:ℂ).re→dist (d (j ((W A).graph z))) (d (j ((W A).graph w)))<ε:=by
  intro X
  obtain ⟨m,axis,_,flat,_⟩:=one_actual_axis_has_unconditional_off_cone_flatness_and_sublinear_original_conjugates s hs normal hS no horizontal vertical
  have mu:‖m‖=1:=by rcases axis with rfl|rfl <;> norm_num [EuclideanSpace.norm_eq,e1,e3,Fin.sum_univ_three]
  have tilt:∀κ>0,∀ε>0,∃R>0,∀q:s.carrier,R≤‖X q‖→κ≤‖‖X q‖⁻¹ • X q-inner ℝ (‖X q‖⁻¹ • X q) m • m‖→
      ‖N (X q)-m‖<ε ∨ ‖N (X q)+m‖<ε:=by
    intro κ kp ε ep
    obtain ⟨R,rp,control⟩:=flat κ kp ε ep
    exact ⟨R,rp,fun q big cone=>(control q big cone).2⟩
  obtain ⟨nc,unit,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  obtain ⟨u,P,_,pu,hu,iso,_,W,compat⟩:=the_actual_transverse_axis_supports_one_compatible_embedded_sheet_on_all_centered_logarithmic_windows s (N ∘ X) nc unit orth horizontal vertical axis mu tilt
  refine ⟨m,u,P,axis,pu,hu,iso,W,compat,?_⟩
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
#print axioms TwoAxisHelicoid.Paper.the_nonfillable_original_two_axis_surface_has_one_true_sheet_whose_bounded_angular_windows_have_vanishing_collar_diameter
