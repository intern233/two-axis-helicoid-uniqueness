import TwoAxisHelicoid.PaperTheOriginalMaterialApproximatesEveryPointOfThePointedMinimalPlaneInsideItsExactAffineHeightSectionEvenAtALimitingCriticalPoint
import TwoAxisHelicoid.PaperEveryOrientedAffineHeightSlabHasOneOriginalMaterialSampleOfComparablePositiveCurvatureAndWithSignedNormalTransverseToAnyIndependentlyPrescribedDirection
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold
open scoped Topology Manifold ContDiff RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

/-- Passing to a true pointed limit commutes with intersection with each exact affine
height plane, including at critical heights. -/
theorem CenteredOriginalPlaneCharts.trace_of_original_exact_affine_sections_is_the_whole_exact_affine_section_of_the_spatial_trace
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}{F:ℂ→E3}
    (A:CenteredOriginalPlaneCharts s q b l F)(T:E3→L[ℝ]ℝ)(surj:Surjective (T ∘ F))(t:ℝ):
    let X:=coordinateToEuclidean ∘ s.position
    let Z:=fun i (v:s.carrier)=>b i • (X v-X (q i))
    range F=materialSetTrace l (fun i=>range (Z i)) →
      materialSetTrace l (fun i=>range (Z i)∩{y|T y=t})=range F∩{y|T y=t}:=by
  intro X Z trace
  ext x
  constructor
  · intro hx
    refine ⟨trace.symm ▸ (show x∈materialSetTrace l (fun i=>range (Z i)) from ?_),?_⟩
    · intro U nb
      exact (hx U nb).mono (fun _ ⟨y,hy,hU⟩=>⟨y,hy.1,hU⟩)
    · by_contra miss
      have op:IsOpen {y:E3|T y≠t}:=isOpen_ne_fun T.continuous continuous_const
      obtain ⟨_,y,⟨_,hi⟩,no⟩:=(hx _ (op.mem_nhds miss)).exists
      exact no hi
  · rintro ⟨⟨u,rfl⟩,hu⟩ U nb
    obtain ⟨r,rp,sub⟩:=Metric.mem_nhds_iff.mp nb
    exact (A.every_exact_affine_section_is_sampled_locally_on_its_own_exact_original_height T surj u rp).mono
      fun i ⟨v,hv,e⟩=>⟨Z i v,⟨mem_range_self _,e.trans hu⟩,sub (mem_ball.mpr hv)⟩

/-- Given a fixed nontrivial real analytic normal observable, the original material on
each exact height has a uniformly nonzero observable inside a bounded window along the
same pointed sequence, with only finitely many exceptional heights per compact interval. -/
theorem CenteredOriginalPlaneCharts.only_locally_finitely_many_original_exact_heights_lose_a_fixed_analytic_signed_normal_test
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}{F:ℂ→E3}
    (A:CenteredOriginalPlaneCharts s q b l F)(cf:Continuous F)
    (limit:TendstoLocallyUniformly (fun i=>s.pointedPhysicalExponential (q i) (b i)) F (l:Filter ℕ))
    {ν:E3→E3}(field:IsGeometricUnitNormalField (range F) ν)
    (dense:∀m:E3,‖m‖=1→∀ε>0,∃x∈range F,dist (ν x) m<ε)(N:s.carrier→E3):
    let X:=coordinateToEuclidean ∘ s.position
    let Z:=fun i (v:s.carrier)=>b i • (X v-X (q i))
    (∀x∈range F,∀w:ℕ→s.carrier,Tendsto (fun i=>Z i (w i)) (l:Filter ℕ) (𝓝 x) →
      Tendsto (N ∘ w) (l:Filter ℕ) (𝓝 (ν x))) →
    (∀T>0,∃ρ>0,∀ᶠ i in (l:Filter ℕ),∀p v:s.carrier,‖Z i p‖<T → dist (Z i v) (Z i p)<ρ →
      ‖N v-N p‖≤8*dist (Z i v) (Z i p)) →
    ∀(T:E3→L[ℝ]ℝ),Surjective (T ∘ F) → ∀(P:E3→ℝ), (∀n:E3,AnalyticAt ℝ P n) →
      (∃n:E3,‖n‖=1 ∧ P n≠0) → ∀K:Set ℝ,IsCompact K →
      {t∈K | ¬∃C>0,∃η>0,∀ᶠ i in (l:Filter ℕ),∃v:s.carrier,
        ‖Z i v‖<C ∧ T (Z i v)=t ∧ η < |P (N v)|}.Finite:=by
  intro X Z desc lips T surj P an nonzero K compact
  apply (A.only_finitely_many_exact_heights_in_a_compact_window_force_an_analytic_gauss_equation_on_the_whole_level cf field dense T surj P an nonzero compact).subset
  rintro t ⟨ht,miss⟩
  refine ⟨ht,?_⟩
  intro u hit
  by_contra nz
  let x:=F u
  let n:=ν x
  let η:=|P n|/2
  have pos:0 < |P n|:=abs_pos.mpr nz
  have env:{m:E3|η < |P m|}∈𝓝 n:= (isOpen_lt continuous_const (continuous_iff_continuousAt.mpr (fun v=>(an v).continuousAt)).abs).mem_nhds (half_lt_self pos)
  obtain ⟨δ,dp,good⟩:=Metric.mem_nhds_iff.mp env
  let w:=fun i=>framedExpMap s.physicalInducedMetric (q i) ((b i)⁻¹ • u)
  have atU:Tendsto (fun i=>Z i (w i)) (l:Filter ℕ) (𝓝 x):=limit.tendstoLocallyUniformlyOn.tendsto_at (s:=univ) (mem_univ u)
  obtain ⟨d,dpos,normal⟩:=uniform_signed_normal_control_near_one_actual_spatial_limit_from_one_marked_material_sample Z N lips w atU (desc x (mem_range_self u) w atU) dp
  have points:=A.every_exact_affine_section_is_sampled_locally_on_its_own_exact_original_height T surj u (lt_min dpos zero_lt_one)
  apply miss
  refine ⟨‖x‖+2,by positivity,η,half_pos pos,?_⟩
  filter_upwards [points,normal] with i some near
  obtain ⟨v,close,exactHeight⟩:=some
  have rad:dist (Z i v) x<1:=close.trans_le (min_le_right _ _)
  have normbound:=dist_triangle (Z i v) x 0
  rw [dist_zero_right,dist_zero_right] at normbound
  exact ⟨v,by linarith only [normbound,rad],exactHeight.trans hit,good (mem_ball.mpr (near v (close.trans_le (min_le_left _ _))))⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalPlaneCharts.trace_of_original_exact_affine_sections_is_the_whole_exact_affine_section_of_the_spatial_trace
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalPlaneCharts.only_locally_finitely_many_original_exact_heights_lose_a_fixed_analytic_signed_normal_test

