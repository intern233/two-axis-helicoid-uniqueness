import TwoAxisHelicoid.PaperOnePhysicalOrientationMakesAllComplexHeightsHolomorphicOnAnyConnectedParameterRegion
import TwoAxisHelicoid.PaperRawDirichletParameter
import TwoAxisHelicoid.PaperRawEndPhysicalCompanionCommonNormal
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Matrix InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- An arbitrary prescribed complex chart of the paper surface, in
particular its original finite conformal end coordinate, gives one
orientation for the very same physical companion in every spatial
direction throughout its connected end region. -/
theorem every_prescribed_original_connected_complex_end_chart_realizes_the_same_material_companion
    (s:PaperSurface){M:Set E3}(hs:s.image=M)(j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3}(normal:IsGeometricUnitNormalField M N){S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (d:OpenPartialHomeomorph M ℂ)(hd:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    {U:Set ℂ}(op:IsOpen U)(conn:IsPreconnected U)(sub:U⊆d.target)
    (K:Set s.carrier)(Y R:s.carrier→RawSpatialCoordinates)
    (rc:Continuous (coordinateToEuclidean ∘ R))(ru:∀q,‖coordinateToEuclidean (R q)‖=1)
    (ro:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (coordinateToEuclidean (R q))=0)
    (law:∀(p:ℂ→s.carrier)(u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖)
    (endRegion:∀z∈U,j.symm (d.symm z)∉K):
    ∃σ:ℝ,(σ=1 ∨ σ= -1) ∧ ∀m:E3,AnalyticOnNhd ℂ (fun z:ℂ=>
      ((inner ℝ m (d.symm z:E3):ℝ):ℂ)+I*((σ*inner ℝ m (coordinateToEuclidean (Y (j.symm (d.symm z)))):ℝ):ℂ)) U:=by
  let _:=S
  let _:=hS.1
  let q:=j.symm ∘ d.symm
  let X:=s.position ∘ q
  let G:=fun p:M=>WithLp.ofLp (p:E3)
  have cart(z:ℂ):coordinateToEuclidean (X z)=(d.symm z:E3):=(jp (q z)).symm.trans (congrArg Subtype.val (j.apply_symm_apply (d.symm z)))
  have id:X=G ∘ d.symm:=by
    funext z
    change X z=WithLp.ofLp (d.symm z:E3)
    rw [←cart,ofLp_coord]
  have charts:∀e∈atlas ℂ M,HarmonicImmersionChart G e:=by
    intro e he z hz
    obtain ⟨reg,harm⟩:=paper_induced_atlas_harmonic ⟨s,hs⟩ hS normal.continuous normal.unit e he
    exact ⟨fun b=>(harm z hz).1.comp_CLM (ContinuousLinearMap.proj b),(harm z hz).2,(reg z hz).2⟩
  have dom:=harmonic_immersion_chart_maximal charts hd
  have geo(z:ℂ)(hz:z∈U):(∀b,HarmonicAt (fun w=>X w b) z) ∧ ConformalCoordinateDerivatives X z ∧ Injective (fderiv ℝ X z):=by
    rw [id]
    exact dom z (sub hz)
  have xd(z:ℂ)(hz:z∈U):DifferentiableAt ℝ X z:=(analyticAt_pi_iff.mpr fun b=>_root_.HarmonicAt.analyticAt ((geo z hz).1 b)).differentiableAt
  let V:=coordinateToEuclidean ∘ R ∘ q
  have vc:ContinuousOn V U:=rc.continuousOn.comp (j.symm.continuous.continuousOn.comp (d.continuousOn_symm.mono sub) (mapsTo_univ _ _)) (mapsTo_univ _ _)
  have orth(z:ℂ)(hz:z∈U)(v:ℂ):inner ℝ (coordinateToEuclidean (fderiv ℝ X z v)) (V z)=0:=by
    let e:=chartAt ℂ (q z)
    have qs:q z∈e.source:=mem_chart_source ℂ _
    obtain ⟨D,_,df⟩:=embedded_surface_parameter_chart_derivative s.closedEmbedding.isEmbedding (s.regular_charts _) qs (xd z hz).hasFDerivAt
    rw [←df]
    exact ro (q z) (D v)
  have physical(z:ℂ)(hz:z∈U):
      HasFDerivAt (Y ∘ q) ((-(rawCrossContinuous (surfaceCartesianEquiv (V z)))).comp (fderiv ℝ X z)) z:=by
    obtain ⟨yd,differential⟩:=law q z (endRegion z hz) (xd z hz)
    apply yd.hasFDerivAt.congr_fderiv
    ext v : 1
    simpa only [V,Function.comp_apply,surfaceCartesian_toEuclidean,ContinuousLinearMap.comp_apply,_root_.neg_apply,rawCrossContinuous_apply] using (differential v).1
  obtain ⟨σ,sgn,an⟩:=one_sign_makes_all_physical_complex_heights_holomorphic_on_a_connected_chart_domain X conn op geo V (Y ∘ q) vc (fun z _=>ru (q z)) orth physical
  refine ⟨σ,sgn,?_⟩
  intro m
  have dot(x:RawSpatialCoordinates):surfaceCartesianEquiv m ⬝ᵥ x=inner ℝ m (coordinateToEuclidean x):=by
    rw [←disk_cartesian_inner,surfaceEuclidean_toCartesian]
  simpa only [dot,cart,q,Function.comp_apply] using an (surfaceCartesianEquiv m)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_prescribed_original_connected_complex_end_chart_realizes_the_same_material_companion
