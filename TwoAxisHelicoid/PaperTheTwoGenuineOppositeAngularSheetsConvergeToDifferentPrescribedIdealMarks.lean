import TwoAxisHelicoid.PaperAnEntireBoundedPhysicalAngleWindowApproachesTheExactIdealMarkOfItsSeed
import TwoAxisHelicoid.PaperAnyCompatibleSystemOfTrueOriginalAngularWindowsCollapsesToItsSeed
import TwoAxisHelicoid.PaperTheTwoStandardSignedTransverseRaysBothCarryCompatibleGenuineLogarithmicSheets
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace Manifold ContDiff
/-- The standard positive and negative physical transverse rays give two
material sheets whose every bounded angular window converges uniformly to its
own actual, distinct, marked point of the original conformal ideal circle. -/
theorem a_nonfillable_original_two_axis_surface_has_two_reflected_log_sheets_converging_to_distinct_physical_axis_marks
    (s:PaperSurface){M:Set E3}(hs:s.image=M)(j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3}(normal:IsGeometricUnitNormalField M N){S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    (d:OpenPartialHomeomorph M ℂ)(atlas:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (core:IsCompact d.sourceᶜ){r R:ℝ}(rp:0<r)(rR:r<R)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (atR:Tendsto (fun p:M=>‖d p‖) (cocompact M) (𝓝 r))
    (cofinal:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K):
    let X:=coordinateToEuclidean ∘ s.position
    ∃(m u:E3)(P:E3→L[ℝ]ℂ),((m=e1 ∧ u=e3) ∨ (m=e3 ∧ u=e1)) ∧
     ∃(posMark negMark:RoundEndIdealCircle r),posMark≠negMark ∧
     ∃(f:s.carrier≃ₜs.carrier)(W:(A:{a:ℝ//0<a})→TrueCenteredAxialLogarithmicWindow s (N ∘ X) m u P A)
       (V:(A:{a:ℝ//0<a})→TrueCenteredAxialLogarithmicWindow s (N ∘ X) m (-u) (-P) A),
       (∀A,∀z:ℂ,∀hz:(W A).threshold≤z.re ∧ |z.im|≤(A:ℝ),∀hy:(V A).threshold≤z.re ∧ |z.im|≤(A:ℝ),(V A).graph ⟨z,hy⟩=f ((W A).graph ⟨z,hz⟩)) ∧
       ∀A,∀ε>0,∃L:ℝ,(∀z:{z:ℂ|(W A).threshold≤z.re ∧ |z.im|≤(A:ℝ)},
         L≤(z:ℂ).re→dist (d (j ((W A).graph z))) (posMark:ℂ)<ε) ∧
         (∀z:{z:ℂ|(V A).threshold≤z.re ∧ |z.im|≤(A:ℝ)},L≤(z:ℂ).re→dist (d (j ((V A).graph z))) (negMark:ℂ)<ε):=by
  intro X
  obtain ⟨m,axis,_,flat,_⟩:=one_actual_axis_has_unconditional_off_cone_flatness_and_sublinear_original_conjugates s hs normal hS no horizontal vertical
  have mu:‖m‖=1:=by rcases axis with rfl|rfl <;> norm_num [EuclideanSpace.norm_eq,e1,e3,Fin.sum_univ_three]
  have tilt:∀κ>0,∀ε>0,∃B>0,∀q:s.carrier,B≤‖X q‖→κ≤‖‖X q‖⁻¹ • X q-inner ℝ (‖X q‖⁻¹ • X q) m • m‖→
      ‖N (X q)-m‖<ε ∨ ‖N (X q)+m‖<ε:=by
    intro κ kp ε ep
    obtain ⟨B,bp,control⟩:=flat κ kp ε ep
    exact ⟨B,bp,fun q big cone=>(control q big cone).2⟩
  obtain ⟨nc,unit,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  obtain ⟨u,P,tag,_,_,_,iso,_,f,W,V,_,_,flip,wc,vc⟩:=both_standard_marked_transverse_axis_rays_carry_reflected_compatible_logarithmic_sheets
    s (N ∘ X) nc unit orth horizontal vertical axis mu tilt
  have hm:IsEmbeddedMinimalPuncturedTorus M:=⟨s,hs⟩
  have ax:x1Axis⊆M:=by
    rintro _ ⟨t,rfl⟩
    obtain ⟨q,eq⟩:=horizontal t
    have h:= (j q).property
    rw [jp,eq] at h
    exact h
  have az:x3Axis⊆M:=by
    rintro _ ⟨t,rfl⟩
    obtain ⟨q,eq⟩:=vertical t
    have h:= (j q).property
    rw [jp,eq] at h
    exact h
  obtain ⟨lines,ends,mv,limits,uniq⟩:=physical_axis_rays_have_injective_ideal_labels hm normal hS ax az d rp rR atlas core target atR cofinal
  obtain ⟨i,k,ik,ui,uk⟩:=the_two_physical_transverse_rays_are_two_distinct_members_of_the_original_ideal_mark_enumeration
    (tag.elim (fun e=>Or.inl ⟨e.1,Or.inl e.2⟩) (fun e=>Or.inr ⟨e.1,Or.inl e.2⟩))
  have cap(z:ℂ)(hz:z∈d.target):‖z‖≤R:=by rw [target] at hz;exact hz.2.le
  have posFam:=every_compatible_family_of_true_physical_log_windows_has_vanishing_collar_diameter s hs j jp normal hS d atlas core (rp.trans rR) cap mu P iso tilt W wc
  have negIso(v:E3):‖fixedNormalProjection m v‖=‖(-P) v‖:=by change ‖fixedNormalProjection m v‖=‖-(P v)‖;rw [norm_neg];exact iso v
  have negFam:=every_compatible_family_of_true_physical_log_windows_has_vanishing_collar_diameter s hs j jp normal hS d atlas core (rp.trans rR) cap mu (-P) negIso tilt V vc
  refine ⟨m,u,P,tag,ends i,ends k,fun eq=>ik (uniq eq),f,W,V,flip,?_⟩
  intro A ε ep
  obtain ⟨B,plus⟩:=an_original_log_window_of_vanishing_diameter_converges_uniformly_to_its_true_seed_mark s j jp d A.2.le (W A)
    (lines i) (fun t=>(mv i t).trans (ui t).symm) (limits i) (posFam A) ε ep
  obtain ⟨D,minus⟩:=an_original_log_window_of_vanishing_diameter_converges_uniformly_to_its_true_seed_mark s j jp d A.2.le (V A)
    (lines k) (fun t=>(mv k t).trans (uk t).symm) (limits k) (negFam A) ε ep
  exact ⟨max B D,fun z far=>plus z ((le_max_left _ _).trans far),fun z far=>minus z ((le_max_right _ _).trans far)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_nonfillable_original_two_axis_surface_has_two_reflected_log_sheets_converging_to_distinct_physical_axis_marks
