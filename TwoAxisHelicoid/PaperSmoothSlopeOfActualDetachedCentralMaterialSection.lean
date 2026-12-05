import TwoAxisHelicoid.PaperEscapingDetachedCentralDisksAcrossTheRawOrigin
import TwoAxisHelicoid.RegularPlaneSectionSmooth
import TwoAxisHelicoid.PaperPhysicalPlanarDiskFamily
import TwoAxisHelicoid.PaperOriginalPatchNormalLimitAtEveryParameter
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Metric Topology InnerProductSpace Manifold
open scoped Topology ContDiff RealInnerProductSpace Manifold

/-- The genuine material section spanning the raw origin is a smooth graph
of slope at most one in isometric plane coordinates. Smoothness and slope
follow from the original regular immersion and its actual Gauss normals. -/
theorem DetachedFlatMaterialDisk.smooth_graph_with_bounded_slope
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){a:ℝ}(ap:0<a)
    {core:s.carrier}{A T ε:ℝ}(small:ε≤1/4):
    ∀D:DetachedFlatMaterialDisk (fun q=>a • coordinateToEuclidean (s.position q)) (fun q=>N (coordinateToEuclidean (s.position q))) core A T ε,
    ∀un:‖N (coordinateToEuclidean (s.position D.p))‖=1,
    ∃h:ℂ→ℝ,ContDiffOn ℝ ∞ h (ball 0 T) ∧
      ∀z∈ball 0 T,‖fderiv ℝ h z‖≤1 ∧
        a • coordinateToEuclidean (s.position (D.chart (concentrationPlaneInclusion un z)))=
          a • coordinateToEuclidean (s.position D.p)+concentrationPlaneInclusion un z+h z • N (coordinateToEuclidean (s.position D.p)):=by
  intro D un
  let X:=coordinateToEuclidean ∘ s.position
  let Y:=fun q=>a • X q
  let m:=N (X D.p)
  let inc:=concentrationPlaneInclusion un
  let F:=fun z:ℂ=>Y (D.chart (inc z))
  let h:=fun z:ℂ=>inner ℝ m (F z-Y D.p)
  let E:=normalReferencePlaneCoordinates un
  let S:=fun w:normalReferencePlane m=>D.chart (w:E3)
  let Yc:=fun q=>a • s.position q
  let Z:=fun w:normalReferencePlane m=>coordinateToEuclidean (Yc (S w))
  obtain ⟨_,_,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  have Ys(q):coordinateToEuclidean (Yc q)=Y q:=map_smul _ _ _
  have eqF:F=Z ∘ E:=by funext z;exact (Ys (S (E z))).symm
  have Ieq(z:ℂ):inc z=(E z:E3):=rfl
  have inBase(z:ℂ)(hz:z∈ball 0 T):inc z∈ball 0 T:=by rw [Ieq];exact mem_ball_zero_iff.mpr ((E.norm_map z).trans_lt (mem_ball_zero_iff.mp hz))
  have tan(z:ℂ):inner ℝ (inc z) m=0:=(normalReferencePlane_mem _ _).mp (E z).property
  have localData(z:ℂ)(hz:z∈ball 0 T):
      ContDiffAt ℝ ∞ F z ∧ ∃L:ℂ→L[ℝ]E3,HasFDerivAt F L z ∧ ∀v,‖L v‖≤2*‖v‖:=by
    let w:=E z
    let p:=S w
    let e:=chartAt ℂ p
    have nb:∀ᶠ v:normalReferencePlane m in 𝓝 w,(v:E3)∈ball 0 T:=
      continuous_subtype_val.continuousAt (isOpen_ball.mem_nhds (inBase z hz))
    have chartC:ContinuousAt D.chart (w:E3):=D.continuous.continuousAt (isOpen_ball.mem_nhds (inBase z hz))
    have ct:ContinuousAt S w:=chartC.comp continuous_subtype_val.continuousAt
    have regular:RegularImmersionChart Yc e:=by
      simpa only [sub_zero] using regular_chart_positive_dilation (s.regular_charts p) ap 0
    have dOrig:=((s.regular_charts p) (e p) (e.map_source (mem_chart_source ℂ p))).1.differentiableAt (by simp)
    have ds:HasFDerivAt (Yc ∘ e.symm) (a • fderiv ℝ (s.position ∘ e.symm) (e p)) (e p):=dOrig.hasFDerivAt.const_smul a
    have perp(v:ℂ):inner ℝ (coordinateToEuclidean (fderiv ℝ (Yc ∘ e.symm) (e p) v)) (N (X p))=0:=by
      rw [ds.fderiv,smul_apply,map_smul,real_inner_smul_left,orth p v,mul_zero]
    have close:‖N (X p)-m‖≤1/4:=(D.graph _ (inBase z hz) (tan z)).2.2.1.le.trans small
    have ri:∀ᶠ v:normalReferencePlane m in 𝓝 w,(normalReferencePlane m).orthogonalProjectionOnto
        (coordinateToEuclidean (Yc (S v))-Y D.p)=v:=by
      filter_upwards [nb] with v hv
      apply Subtype.ext
      rw [Ys]
      exact (normalReferencePlane_projection (n:=m) un _).trans (D.graph _ hv ((normalReferencePlane_mem _ _).mp v.property)).2.2.2
    obtain ⟨sm,L,der,bound⟩:=regular_surface_plane_section_smooth regular un close ct (mem_chart_source ℂ p) perp ri
    rw [eqF]
    refine ⟨sm.comp z E.contDiff.contDiffAt,L.comp E.toContinuousLinearEquiv.toContinuousLinearMap,der.comp z E.toContinuousLinearEquiv.hasFDerivAt,?_⟩
    intro v
    exact (bound (E v)).trans_eq (by rw [E.norm_map])
  refine ⟨h,?_,?_⟩
  · intro z hz
    exact ((innerSL ℝ m).contDiff.contDiffAt.comp z ((localData z hz).1.sub contDiffAt_const)).contDiffWithinAt
  · intro z hz
    obtain ⟨_,L,der,bound⟩:=localData z hz
    have perp(v:ℂ):inner ℝ (L v) (N (X (D.chart (inc z))))=0:=by
      have orig:=normal.perpendicular (fun w=>a⁻¹ • F w) z _ (der.const_smul a⁻¹) (.of_forall (fun w=>by
        change a⁻¹ • (a • X (D.chart (inc w)))∈s.image
        rw [smul_smul,inv_mul_cancel₀ ap.ne',one_smul];exact ⟨_,rfl⟩)) v
      change inner ℝ (a⁻¹ • L v) (N (a⁻¹ • (a • X (D.chart (inc z)))))=0 at orig
      rw [smul_smul,inv_mul_cancel₀ ap.ne',one_smul,real_inner_smul_left] at orig
      exact (mul_eq_zero.mp orig).resolve_left (inv_ne_zero ap.ne')
    have dh:HasFDerivAt h ((innerSL ℝ m).comp L) z:=(innerSL ℝ m).hasFDerivAt.comp z (der.sub_const (Y D.p))
    constructor
    · rw [dh.fderiv]
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro v
      have R:‖m-N (X (D.chart (inc z)))‖≤1/4:=(norm_sub_rev _ _).trans_le ((D.graph _ (inBase z hz) (tan z)).2.2.1.le.trans small)
      have eq:inner ℝ (m-N (X (D.chart (inc z)))) (L v)=inner ℝ m (L v):=by
        rw [inner_sub_left,show inner ℝ (N (X (D.chart (inc z)))) (L v)=0 from (real_inner_comm _ _).trans (perp v),sub_zero]
      change ‖inner ℝ m (L v)‖≤1*‖v‖
      rw [Real.norm_eq_abs,←eq]
      exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul R (bound v) (norm_nonneg _) (by norm_num)).trans (by linarith only [norm_nonneg v]))
    · have graph:fixedNormalProjection m (F z-Y D.p)=inc z:=(D.graph _ (inBase z hz) (tan z)).2.2.2
      rw [fixedNormalProjection_apply,projectedTangentVelocity] at graph
      have eq:inner ℝ (F z-Y D.p) m=h z:=real_inner_comm _ _
      rw [eq] at graph
      change F z=Y D.p+inc z+h z • m
      calc
        F z=Y D.p+(F z-Y D.p-h z • m)+h z • m:=by abel
        _ =_:=by rw [graph]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.DetachedFlatMaterialDisk.smooth_graph_with_bounded_slope

