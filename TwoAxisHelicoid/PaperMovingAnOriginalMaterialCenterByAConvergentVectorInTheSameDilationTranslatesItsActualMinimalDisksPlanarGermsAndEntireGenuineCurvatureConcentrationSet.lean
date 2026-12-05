import TwoAxisHelicoid.PaperAPlanarGermOrLocalHeightExtremumOfOneTranslatedOriginalLimitDiskPropagatesOverEveryActualMinimalDiskMeetingItAtTheSamePoint
import TwoAxisHelicoid.PaperActualCurvatureConcentrationsInAnyMovingSecondaryZoomFormAClosedSetAndEachAdmitsNormalizedConvergingOriginalCoresWithGrowingSelfControlledIntrinsicWindowsOnTheSameFilter

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff

theorem a_convergent_change_of_material_center_translates_every_actual_common_filter_flat_germ
    {s:PaperSurface}{q p:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}{x n d:E3}{h:ℝ}
    (shift:Tendsto (fun i=>coordinateToEuclidean (centeredCurvatureDilation s.position (q i) (b i) (p i))) (l:Filter ℕ) (𝓝 d))
    (seed:HasCenteredOriginalFlatGerm s q b l n h x):
    HasCenteredOriginalFlatGerm s p b l n (h-inner ℝ n d) (x-d) := by
  obtain ⟨Q,u,hu,atX,height⟩:=seed
  let D:=ball (0:ℂ) Q.radius
  let U:=fun i=>centeredCurvatureDilation s.position (q i) (b i)
  let V:=fun i=>centeredCurvatureDilation s.position (p i) (b i)
  let d':=surfaceCartesianEquiv d
  let F:=fun z=>Q.position z-d'
  have dd:coordinateToEuclidean d'=d:=surfaceEuclidean_toCartesian d
  have c:Tendsto (fun i=>U i (p i)) (l:Filter ℕ) (𝓝 d'):=by
    simpa only [Function.comp_def,surfaceCartesian_toEuclidean] using (surfaceCartesianEquiv.continuous.tendsto d).comp shift
  have eq(i:ℕ):V i ∘ Q.parameter i=fun z=>(U i ∘ Q.parameter i) z-U i (p i):=by
    funext z
    simp only [U,V,Function.comp_apply,centeredCurvatureDilation,smul_sub]
    abel
  have cv:TendstoLocallyUniformlyOn (fun i=>V i ∘ Q.parameter i) F (l:Filter ℕ) D:=by
    apply (Q.values.sub (c.tendstoUniformlyOn_const D).tendstoLocallyUniformlyOn).congr_inseparable
    exact .of_forall fun i z _=>Inseparable.of_eq (congrFun (eq i) z).symm
  have jets:TendstoLocallyUniformlyOn (fun i=>fderiv ℝ (V i ∘ Q.parameter i)) (fderiv ℝ F) (l:Filter ℕ) D:=by
    apply (Q.derivatives.congr_inseparable ?_).congr_right
    · intro z _;exact (fderiv_sub_const (𝕜:=ℝ) d').symm
    · exact .of_forall fun i z _=>Inseparable.of_eq (by rw [eq i,fderiv_sub_const])
  let P:CenteredOriginalLimitDisk s p b l:=⟨Q.radius,Q.positive,Q.parameter,F,
    fun z hz=>(Q.analytic z hz).sub analyticAt_const,fun z hz=>(Q.harmonic z hz).sub (harmonicAt_const _),
    fun z hz=>by simpa only [F,ConformalCoordinateDerivatives,Pi.sub_apply,fderiv_sub_const] using Q.conformal z hz,
    fun z hz=>by simpa only [F,fderiv_sub_const] using Q.regular z hz,
    fun i z hz=>by rw [show centeredCurvatureDilation s.position (p i) (b i) ∘ Q.parameter i= _ from eq i];exact (Q.differentiable i z hz).sub_const _,cv,jets⟩
  refine ⟨P,u,hu,by change coordinateToEuclidean (Q.position u-d')=x-d;rw [map_sub,atX,dd],?_⟩
  filter_upwards [height] with z flat
  change inner ℝ n (coordinateToEuclidean (Q.position z-d'))=h-inner ℝ n d
  rw [map_sub,inner_sub_right,flat,dd]

/-- Concentration measured about a translated center corresponds exactly to
concentration at the shifted spatial point of the original secondary frame. -/
theorem every_true_secondary_curvature_concentration_translates_back_to_the_old_center_on_the_same_filter
    (s:PaperSurface)(a t:ℕ→ℝ)(o c:ℕ→E3)(l:Filter ℕ){d:E3}
    (shift:Tendsto (fun i=>(t i)⁻¹ • (c i-o i)) l (𝓝 d)):
    ∀{z:E3},z∈ActualSecondaryCurvatureConcentrations s a t c l→z+d∈ActualSecondaryCurvatureConcentrations s a t o l := by
  intro z member ε ep B
  filter_upwards [member (ε/2) (half_pos ep) B,Metric.tendsto_nhds.mp shift (ε/2) (half_pos ep)] with i ⟨p,close,high⟩ near
  let v:=(t i)⁻¹ • (a i • coordinateToEuclidean (s.position p)-c i)
  let w:=(t i)⁻¹ • (c i-o i)
  have eq:(t i)⁻¹ • (a i • coordinateToEuclidean (s.position p)-o i)=v+w:=by
    dsimp only [v,w];rw [←smul_add];congr 1;abel
  refine ⟨p,?_,high⟩
  rw [eq]
  have bound:=dist_triangle (v+w) (z+w) (z+d)
  rw [dist_add_right,dist_add_left] at bound
  exact bound.trans_lt (by linarith only [show dist v z<ε/2 from close,show dist w d<ε/2 from near])

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_convergent_change_of_material_center_translates_every_actual_common_filter_flat_germ
#print axioms TwoAxisHelicoid.Paper.every_true_secondary_curvature_concentration_translates_back_to_the_old_center_on_the_same_filter
