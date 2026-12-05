import TwoAxisHelicoid.PaperRawNormalWithHarmonicAreaCharts
import TwoAxisHelicoid.PaperPhysicalChartFullNormalSign
import TwoAxisHelicoid.RawRoundAnnularCollar
import TwoAxisHelicoid.MaximalHarmonicImmersionChart
import TwoAxisHelicoid.PStarSurfaceFirstHit
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle Complex InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- One oriented, injective analytic conformal parameter covers all sufficiently
far material. Its domain can be the actual entire annulus in either modulus
case. The normal is a single continuous unit normal on the whole surface. -/
theorem every_original_surface_has_one_oriented_conformal_annular_parameter_covering_its_whole_true_exterior
    (s:PaperSurface):
    let X:=coordinateToEuclidean ∘ s.position
    ∃(D:TopologicalSpace.Opens ℂ)(Y:ℂ→Fin 3→ℝ)(N:s.carrier→E3)(B:ℝ),0<B ∧
      (∃r R:ℝ,0≤r ∧ r<R ∧ (D:Set ℂ)={z|r<‖z‖ ∧ ‖z‖<R}) ∧
      Continuous N ∧ (∀p,‖N p‖=1) ∧
      (∀p v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p) v)) (N p)=0) ∧
      (∀z∈D,Y z∈range s.position) ∧ (∀z∈D,AnalyticAt ℝ Y z) ∧
      (∀z∈D,ConformalCoordinateDerivatives Y z) ∧ (∀z∈D,Injective (fderiv ℝ Y z)) ∧
      InjOn Y D ∧ (∀z∈D,∀m,Y z=s.position m→coordinateToEuclidean (harmonicChartNormal Y z)=N m) ∧
      ∀m, B≤‖X m‖→∃z∈D,Y z=s.position m:=by
  intro X
  obtain ⟨d,r,R,rn,rr,dt,core,geo⟩:∃(d:OpenPartialHomeomorph s.carrier ℂ)(r R:ℝ),
      0≤r ∧ r<R ∧ d.target={z|r<‖z‖ ∧ ‖z‖<R} ∧ IsCompact d.sourceᶜ ∧ HarmonicImmersionChart s.position d:=by
    obtain ⟨_,S,cm,_,_,_,_,atlasData,_⟩:=s.raw_end_has_oriented_global_isometric_conjugate
    let _:=S
    let _:=cm
    obtain ⟨d,r,R,rn,rr,hol,core,form,_,_⟩:=paper_punctured_torus_round_end_chart s.modelTorus s.topologicalType
    exact ⟨d,r,R,rn,rr,form,core,harmonic_immersion_chart_maximal atlasData hol⟩
  have emb:IsClosedEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  obtain ⟨b,bp,small⟩:=(core.image emb.continuous).isBounded.exists_pos_norm_le
  let D:TopologicalSpace.Opens ℂ:=⟨d.target,d.open_target⟩
  let Y:=s.position ∘ d.symm
  have analytic(z:ℂ)(hz:z∈D):AnalyticAt ℝ Y z:=analyticAt_pi_iff.mpr fun k=>_root_.HarmonicAt.analyticAt ((geo z hz).1 k)
  obtain ⟨N,cn,unit,orth,_⟩:=s.raw_normal_with_physical_harmonic_parameters
  let V:=N ∘ d.symm
  have vc:ContinuousOn V (D:Set ℂ):=cn.comp_continuousOn d.continuousOn_symm
  have conn:IsPreconnected (D:Set ℂ):=by change IsPreconnected d.target;rw [dt];exact complex_open_annulus_isPreconnected rn
  let _ : PreconnectedSpace D:=isPreconnected_iff_preconnectedSpace.mp conn
  let f:C(D,Fin 3→ℝ):=⟨_,surfaceCartesianEquiv.continuous.comp (continuousOn_iff_continuous_domRestrict.mp vc)⟩
  have cc:ContinuousOn (harmonicChartNormal Y) (D:Set ℂ):=fun z hz=>(harmonicChartNormal_data (analytic z hz) (geo z hz).2.1 (geo z hz).2.2).1.continuousAt.continuousWithinAt
  let h:C(D,Fin 3→ℝ):=⟨_,continuousOn_iff_continuous_domRestrict.mp cc⟩
  have nz(z:D):h z≠0:=by
    have length:dotProduct (h z) (h z)=1:=(harmonicChartNormal_data (analytic z z.2) (geo z z.2).2.1 (geo z z.2).2.2).2.2.2.2.2.1
    rintro zero
    rw [zero,zero_dotProduct] at length
    exact zero_ne_one length
  have sign(z:D):f z=h z ∨ f z= -h z:=by
    have n:=immersed_parametrization_normal s.closedEmbedding.isEmbedding s.regular_charts
      (show Y z=s.position (d.symm z) from rfl)
      (show ∀ᶠ w in 𝓝 (z:ℂ),Y w∈range s.position from Eventually.of_forall fun w=>mem_range_self _)
      (analytic z z.2).contDiffAt (geo z z.2).2.2 (orth (d.symm z))
    rcases harmonic_chart_physical_normal_choices (analytic z z.2) (geo z z.2).2.1 (geo z z.2).2.2 _ (unit _) n with e|e
    · exact Or.inl ((congrArg surfaceCartesianEquiv e).trans (surfaceCartesian_toEuclidean _))
    · right
      change surfaceCartesianEquiv (N (d.symm z))= -harmonicChartNormal Y z
      simpa only [map_neg,surfaceCartesian_toEuclidean] using congrArg surfaceCartesianEquiv e
  have signed:∃σ:ℝ,(σ=1 ∨ σ= -1) ∧ ∀z∈D,coordinateToEuclidean (harmonicChartNormal Y z)=σ • N (d.symm z):=by
    rcases continuous_signed_normal_unique f h nz sign with pos|neg
    · refine ⟨1,Or.inl rfl,fun z hz=>?_⟩
      have e:surfaceCartesianEquiv (N (d.symm z))=harmonicChartNormal Y z:=pos ⟨z,hz⟩
      rw [one_smul,←e];rfl
    · refine ⟨-1,Or.inr rfl,fun z hz=>?_⟩
      have e:surfaceCartesianEquiv (N (d.symm z))= -harmonicChartNormal Y z:=neg ⟨z,hz⟩
      rw [neg_one_smul,show harmonicChartNormal Y z= -surfaceCartesianEquiv (N (d.symm z)) by rw [e,neg_neg],map_neg];rfl
  obtain ⟨σ,sg,align⟩:=signed
  refine ⟨D,Y,fun p=>σ • N p,b+1,by positivity,⟨r,R,rn,rr,dt⟩,(show Continuous (fun p=>σ • N p) from (continuous_iff_continuousAt.mpr fun p=>(continuousAt_const (y:=σ)).smul (cn.continuousAt (x:=p)))),?_,?_,
    fun z _=>mem_range_self _,analytic,fun z hz=>(geo z hz).2.1,fun z hz=>(geo z hz).2.2,
    s.closedEmbedding.injective.injOn.comp d.symm.injOn (mapsTo_univ _ _),?_,?_⟩
  · intro p
    rcases sg with eqn|eqn <;> simp [eqn,unit]
  · intro p v
    rw [real_inner_smul_right,orth,mul_zero]
  · intro z hz m eqn
    exact (s.closedEmbedding.injective eqn) ▸ align z hz
  · intro m high
    have inside:m∈d.source:=by
      by_contra miss
      have u:=small _ (mem_image_of_mem X (show m∈d.sourceᶜ from miss))
      linarith
    exact ⟨d m,d.map_source inside,congrArg s.position (d.left_inv inside)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_original_surface_has_one_oriented_conformal_annular_parameter_covering_its_whole_true_exterior
