import TwoAxisHelicoid.PaperUniformlySublinearImaginaryHeightForcesVanishingAxialQuadraticMassOnEveryDeepCircle
import TwoAxisHelicoid.PaperOneActualHolomorphicHeightHasUniformTransverseControlInThePrescribedFullRoundEndCollar
noncomputable section
namespace TwoAxisHelicoid.Paper
open Function Set Metric Filter Topology Complex MeasureTheory Matrix InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

theorem each_actual_material_circle_of_the_nonfillable_end_has_vanishing_relative_axial_energy
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    (j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph M ℂ){r R:ℝ}(rp:0<r)(rr:r<R)
    (atlas:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (cofinal:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K):
    let X:=fun z:ℂ=>(d.symm z:E3)
    let A:=fun u:ℝ=>Real.circleAverage (fun z=>‖X z‖^2) 0 u
    ∃m:E3,(m=e1 ∨ m=e3) ∧
      (∀D:ℝ,∃v∈Ioc r R,∀u∈Ioo r v,D≤A u) ∧
      ∀ε>0,∃v∈Ioc r R,∀u∈Ioo r v,0<A u ∧ 0≤Real.circleAverage (fun z=>inner ℝ m (X z)^2) 0 u/A u ∧
        Real.circleAverage (fun z=>inner ℝ m (X z)^2) 0 u/A u<ε:=by
  intro X A
  obtain ⟨m,H,t,axis,ht,hol,re,sub⟩:=in_the_given_finite_collar_one_holomorphic_height_has_uniform_transverse_control_along_the_whole_ideal_circle
    s hs normal hS no horizontal vertical j jp d rp rr atlas target cofinal
  have cls:IsClosed M:=hs ▸ (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding).isClosed_range
  have inc:{z:ℂ|r<‖z‖ ∧ ‖z‖<t}⊆d.target:=by rw [target];exact fun _ hz=>⟨hz.1,hz.2.trans_le ht.2⟩
  have cont:ContinuousOn (fun z=>‖X z‖) {z:ℂ|r<‖z‖ ∧ ‖z‖<t}:=
    (continuous_subtype_val.comp_continuousOn (d.continuousOn_symm.mono inc)).norm
  have escape(D:ℝ):∃v>r,∀z:ℂ,r<‖z‖→‖z‖<v→D<‖X z‖:=by
    obtain ⟨v,hv,far⟩:=cofinal (Subtype.val ⁻¹' closedBall (0:E3) D) (cls.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage (isCompact_closedBall _ _))
    exact ⟨v,hv,fun z hz hvz=>lt_of_not_ge (fun small=>far z hz hvz (mem_closedBall_zero_iff.mpr small))⟩
  obtain ⟨large,thin⟩:=uniformly_sublinear_imaginary_part_forces_vanishing_real_quadratic_mass_on_all_concentric_circles rp ht.1 H (fun z=>‖X z‖) hol cont escape (by
    intro ε ep
    obtain ⟨v,hv,b⟩:=sub 1 ε ep
    exact ⟨v,hv.1,fun w lo hi=>(b w lo hi).1⟩)
  refine ⟨m,axis,?_,?_⟩
  · intro D
    obtain ⟨v,hv,b⟩:=large D
    exact ⟨v,⟨hv.1,hv.2.trans ht.2⟩,b⟩
  · intro ε ep
    obtain ⟨v,hv,b⟩:=thin ε ep
    refine ⟨v,⟨hv.1,hv.2.trans ht.2⟩,?_⟩
    intro u hu
    simpa only [re] using b u hu
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_actual_material_circle_of_the_nonfillable_end_has_vanishing_relative_axial_energy
