import TwoAxisHelicoid.PaperDifferentTransverseMaterialComponentsOfAnActualOriginalSpiralGapEachConsumeTheWholeAreaOfAnyCommonCartesianDiskInThatGap
import TwoAxisHelicoid.PaperEveryContinuousTransverseMaterialProjectionSectionOfTheOriginalDilatedSurfaceHasARealAnalyticPhysicalHeightAtEveryInteriorPoint
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric MeasureTheory Manifold Complex InnerProductSpace Matrix
open scoped Matrix Topology RealInnerProductSpace ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
/-- Transverse material sections in the given original dilation give a
true Riemannian area lower bound in any moving recentered spatial window. -/
theorem disjoint_transverse_original_projection_sections_in_a_centered_dilation_force_the_original_area_to_count_each_whole_projected_disk
    (s:PaperSurface){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν){a:ℝ}(ap:0<a)(p:s.carrier)
    {n:E3}(un:‖n‖=1){U:Set ℂ}(op:IsOpen U){B:Set E3}(N:ℕ)(g:Fin N→ℂ→s.carrier)
    (dis:Pairwise (Disjoint on (fun j=>g j '' U)))(cont:∀j,ContinuousOn (g j) U):
    let Z:=coordinateToEuclidean ∘ centeredCurvatureDilation s.position p a
    let P:=concentrationPlaneProjection un
    (∀j,∀z∈U,P (Z (g j z))=z ∧ Z (g j z)∈B ∧ inner ℝ n (ν (coordinateToEuclidean (s.position (g j z))))≠0) →
    (N:ℝ≥0∞)*volume U≤(ENNReal.ofReal a)^2*s.physicalRiemannianArea (Z ⁻¹' B) := by
  classical
  intro Z P law
  let _:MeasurableSpace s.carrier:=borel s.carrier
  let _:BorelSpace s.carrier:=⟨rfl⟩
  let X:=coordinateToEuclidean ∘ s.position
  let c:=P (a • X p)
  let k:=fun w:ℂ=>a⁻¹ • (w+c)
  have raw(v:s.carrier):Z v=a • X v-a • X p:=by dsimp only [Z,X,Function.comp_apply,centeredCurvatureDilation];rw [map_smul,map_sub,smul_sub]
  have proj(j:Fin N)(z:ℂ)(hz:z∈U):P (a • X (g j z))=z+c:=by
    have h:=(law j z hz).1
    rw [raw,map_sub] at h
    exact sub_eq_iff_eq_add.mp h
  have arg(j:Fin N)(z:ℂ)(hz:z∈U):P (X (g j z))=k z:=by
    have h:=proj j z hz
    rw [map_smul] at h
    simpa only [inv_smul_smul₀ ap.ne'] using congrArg (fun v:ℂ=>a⁻¹ • v) h
  have iso(v:E3):‖fixedNormalProjection n v‖=‖P v‖:=by
    change ‖fixedNormalProjection n v‖=‖(normalReferencePlaneCoordinates un).symm ((normalReferencePlane n).orthogonalProjectionOnto v)‖
    rw [LinearIsometryEquiv.norm_map]
    change _=‖((normalReferencePlane n).orthogonalProjectionOnto v:E3)‖
    rw [normalReferencePlane_projection un]
  let V:=fun j:Fin N=>fun w:ℂ=>s.position (g j w)
  have sm(j:Fin N)(z:ℂ)(hz:z∈U):ContDiffAt ℝ ∞ (V j) z:=by
    apply AnalyticAt.contDiffAt
    apply analyticAt_pi_iff.mpr
    intro l
    let h:E3→L[ℝ]ℝ:=(ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3=>ℝ) l).comp (PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin 3=>ℝ)).toContinuousLinearMap
    obtain ⟨f,an,eq⟩:=each_linear_physical_height_has_a_real_analytic_germ_in_transverse_projection_coordinates s normal P iso h (g j z) (law j z hz).2.2
    have ak:AnalyticAt ℝ k z:=by
      have aa:AnalyticAt ℝ (fun _:ℂ=>a⁻¹) z:=analyticAt_const
      have ab:AnalyticAt ℝ (fun w:ℂ=>w+c) z:=analyticAt_id.add analyticAt_const
      exact aa.smul ab
    have af:AnalyticAt ℝ (f ∘ k) z:=(arg j z hz ▸ an).comp ak
    apply af.congr
    filter_upwards [((cont j).continuousAt (op.mem_nhds hz)).tendsto.eventually eq,op.mem_nhds hz] with w hw wu
    change f (k w)=h (X (g j w))
    rw [←arg j w wu]
    exact hw.symm
  let F:=fun j:Fin N=>fun w:ℂ=>a • X (g j w)
  have dv(j:Fin N)(z:ℂ)(hz:z∈U):DifferentiableAt ℝ (F j) z:=
    (coordinateToEuclidean.differentiableAt.comp z ((sm j z hz).differentiableAt (by simp))).const_smul a
  have deriv(j:Fin N)(z:ℂ)(hz:z∈U):P.comp (fderiv ℝ (F j) z)=ContinuousLinearMap.id ℝ ℂ:=by
    have diff:=P.hasFDerivAt.comp z (dv j z hz).hasFDerivAt
    have rep:(P ∘ F j)=ᶠ[𝓝 z] fun w=>w+c:=by
      filter_upwards [op.mem_nhds hz] with w hw
      exact proj j w hw
    exact diff.unique (((hasFDerivAt_id z).add_const c).congr_of_eventuallyEq rep)
  have inj(j:Fin N)(z:ℂ)(hz:z∈U):Injective (fderiv ℝ (V j) z):=by
    have df:fderiv ℝ (F j) z=a • (coordinateToEuclidean.comp (fderiv ℝ (V j) z)):=
      ((coordinateToEuclidean.hasFDerivAt.comp z ((sm j z hz).differentiableAt (by simp)).hasFDerivAt).const_smul a).fderiv
    intro u v eq
    have eq₀:fderiv ℝ (F j) z u=fderiv ℝ (F j) z v:=by rw [df];simp only [_root_.smul_apply,ContinuousLinearMap.comp_apply,eq]
    calc
      u=(P.comp (fderiv ℝ (F j) z)) u:=by rw [deriv j z hz];rfl
      _=(P.comp (fderiv ℝ (F j) z)) v:=congrArg P eq₀
      _=v:=by rw [deriv j z hz];rfl
  let D:=fun j:Fin N=>g j '' U
  have area(j:Fin N):IsOpen (D j) ∧ volume U≤(ENNReal.ofReal a)^2*s.physicalRiemannianArea (D j):=by
    have gi:InjOn (g j) U:=fun u hu v hv eq=>(law j u hu).1.symm.trans ((congrArg (P ∘ Z) eq).trans (law j v hv).1)
    obtain ⟨Φ,rep,dom⟩:=embedded_surface_parameter_partial_chart s.closedEmbedding.isEmbedding s.regular_charts ⟨U,op⟩ (sm j) (inj j) gi
    have openImage:IsOpen (D j):=by
      have eq:Φ '' Φ.source=Φ.target:=by
        ext q;constructor
        · rintro ⟨z,hz,rfl⟩;exact Φ.map_source' hz
        · intro h;exact ⟨Φ.symm q,Φ.symm.map_source' h,Φ.right_inv' h⟩
      rw [rep,dom] at eq
      change D j=Φ.target at eq
      rw [eq];exact Φ.open_target
    have area:=rescaled_parameter_riemannian_area_lower (s:=s) ap (show (0:ℝ)<1 by norm_num) Φ op.measurableSet (show U⊆Φ.source from dom ▸ Subset.rfl)
    rw [rep] at area
    have bound(z:ℂ)(hz:z∈U)(v:ℂ):1*‖v‖≤‖fderiv ℝ (F j) z v‖:=by
      have id:P (fderiv ℝ (F j) z v)=v:=congrArg (fun L:ℂ→L[ℝ]ℂ=>L v) (deriv j z hz)
      exact (one_mul ‖v‖).le.trans ((congrArg norm id.symm).le.trans ((concentrationPlaneProjection_properties un).2.2.1 _))
    have res:=area bound
    rw [normalized_modelHaar_area_factor] at res
    exact ⟨openImage,by simpa only [one_pow,ENNReal.ofReal_one,one_mul] using res⟩
  have sub(j:Fin N):D j⊆Z ⁻¹' B:=by rintro _ ⟨z,hz,rfl⟩;exact (law j z hz).2.1
  calc
    _=∑_j:Fin N,volume U:=by simp [nsmul_eq_mul]
    _≤∑j:Fin N,(ENNReal.ofReal a)^2*s.physicalRiemannianArea (D j):=Finset.sum_le_sum fun j _=>(area j).2
    _=(ENNReal.ofReal a)^2*s.physicalRiemannianArea (⋃j,D j):=by rw [measure_iUnion dis (fun i=>(area i).1.measurableSet),tsum_fintype,Finset.mul_sum]
    _≤_:=mul_le_mul_of_nonneg_left (measure_mono (iUnion_subset sub)) bot_le
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.disjoint_transverse_original_projection_sections_in_a_centered_dilation_force_the_original_area_to_count_each_whole_projected_disk
