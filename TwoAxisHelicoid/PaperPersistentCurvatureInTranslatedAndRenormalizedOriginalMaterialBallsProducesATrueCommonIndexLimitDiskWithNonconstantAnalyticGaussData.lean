import TwoAxisHelicoid.PaperAnyPersistentPositiveCurvatureAtTheActualCentersOfUniformlyRegularDilationBallsSurvivesAsANonzeroGaussDerivativeInAnOriginalIndexLimitChart
import TwoAxisHelicoid.PaperEveryMarkedPointOfASpatiallyCurvatureBoundedOriginalZoomHasAnActualCommonIndexConformalMinimalDiskWithUniformPhysicalChords
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

theorem original_material_curvature_bounded_below_at_a_regular_moving_mark_yields_a_centered_limit_disk_through_it_with_a_nonzero_gauss_jet
    (s:PaperSurface)(l:Ultrafilter ℕ)(q p:ℕ→s.carrier)(b:ℕ→ℝ)(μ:ℝ)(mp:0<μ){e:ℝ}(ep:0<e):
    let Y:=fun i=>centeredCurvatureDilation s.position (q i) (b i)
    let X:=fun i=>centeredCurvatureDilation s.position (p i) (μ*b i)
    ∀{c:Fin 3→ℝ},Tendsto (fun i=>Y i (p i)) (l:Filter ℕ) (𝓝 c) →
    (∀ᶠ i in (l:Filter ℕ),0<b i ∧ e≤ surfaceCurvatureScale s.position (p i)/(μ*b i) ∧ ∀z:s.carrier,‖coordinateToEuclidean (X i z)‖≤1 → surfaceCurvatureScale (X i) z≤2) →
    ∃(Q:CenteredOriginalLimitDisk s q b l)(g:ℂ→ℂ),Q.radius=1/4096 ∧ Q.position 0=c ∧
      AnalyticOnNhd ℂ g (ball 0 Q.radius) ∧ deriv g 0≠0 ∧
      (∀z∈ball 0 Q.radius,HasFDerivAt Q.position (μ⁻¹ • nullRealDerivative (finiteGaussTriple (g z) 1)) z) := by
  classical
  intro Y X c center bounds
  let U:=ball (0:ℂ) (1/4096)
  obtain ⟨φ,F,g,f0,fa,fh,ag,ng,fj,row,lim,dlim⟩:=positive_curvature_of_the_same_material_marks_on_an_ultrafilter_survives_in_the_analytic_gauss_jet_of_a_common_index_centered_minimal_limit_disk s l (fun i=>μ*b i) p ep (bounds.mono fun i h=>⟨mul_pos mp h.1,h.2⟩)
  let good:=fun i=>φ i 0=p i ∧ InjOn (φ i) U ∧ ∀z∈U,DifferentiableAt ℝ (X i ∘ φ i) z
  have frequent:∀ᶠ i in (l:Filter ℕ),good i:=row
  let ψ:=fun i=>if good i then φ i else fun _=>p i
  let P:=fun z=>c+μ⁻¹ • F z
  have recoverPoint(i:ℕ)(w:s.carrier):Y i w=Y i (p i)+μ⁻¹ • X i w:=by
    dsimp only [Y,X,centeredCurvatureDilation]
    rw [smul_smul,←mul_assoc,inv_mul_cancel₀ mp.ne',one_mul,←smul_add]
    congr 1;abel
  have recoverPointφ(i:ℕ)(g:good i):Y i ∘ ψ i=fun z=>Y i (p i)+μ⁻¹ • (X i ∘ φ i) z:=by
    funext z;simpa only [ψ,ite_eq_left g,comp_apply] using recoverPoint i (φ i z)
  have pf(i:ℕ)(g:good i)(z:ℂ)(hz:z∈U):HasFDerivAt (Y i ∘ ψ i) (μ⁻¹ • fderiv ℝ (X i ∘ φ i) z) z:=by
    rw [recoverPointφ i g];exact (((g.2.2 z hz).hasFDerivAt.const_smul μ⁻¹).const_add _)
  have dP(z:ℂ)(hz:z∈U):HasFDerivAt P (μ⁻¹ • fderiv ℝ F z) z:=(((fa z hz).differentiableAt.hasFDerivAt.const_smul μ⁻¹).const_add _)
  let L:(Fin 3→ℝ)→L[ℝ](Fin 3→ℝ):=μ⁻¹ • ContinuousLinearMap.id ℝ _
  let A:(ℂ→L[ℝ](Fin 3→ℝ))→L[ℝ](ℂ→L[ℝ](Fin 3→ℝ)):=μ⁻¹ • ContinuousLinearMap.id ℝ _
  have posLim:TendstoLocallyUniformlyOn (fun i=>Y i ∘ ψ i) P (l:Filter ℕ) U:=by
    apply ((center.tendstoUniformlyOn_const U).tendstoLocallyUniformlyOn.add (L.uniformContinuous.comp_tendstoLocallyUniformlyOn lim)).congr_inseparable
    filter_upwards [frequent] with i g
    intro z _
    exact Inseparable.of_eq (congrFun (recoverPointφ i g) z).symm
  have jetLim:TendstoLocallyUniformlyOn (fun i=>fderiv ℝ (Y i ∘ ψ i)) (fderiv ℝ P) (l:Filter ℕ) U:=by
    apply ((A.uniformContinuous.comp_tendstoLocallyUniformlyOn dlim).congr_inseparable ?_).congr_right
    · intro z hz;exact (dP z hz).fderiv.symm
    · filter_upwards [frequent] with i g
      intro z hz;exact Inseparable.of_eq (pf i g z hz).fderiv.symm
  have conf(z:ℂ)(hz:z∈U):ConformalCoordinateDerivatives P z:=by
    rw [conformalCoordinateDerivatives_iff_dot (dP z hz).differentiableAt,(dP z hz).fderiv]
    obtain ⟨eq,orth⟩:=(conformalCoordinateDerivatives_iff_dot (fa z hz).differentiableAt).mp (fj z hz).2.1
    simp only [_root_.smul_apply,smul_dotProduct,dotProduct_smul,smul_eq_mul]
    exact ⟨by rw [eq],by rw [orth];ring⟩
  have regular(z:ℂ)(hz:z∈U):Injective (fderiv ℝ P z):=by
    rw [(dP z hz).fderiv];intro x y eq;exact (fj z hz).2.2 ((smul_right_injective _ (inv_ne_zero mp.ne')) eq)
  have diff(i:ℕ)(z:ℂ)(hz:z∈U):DifferentiableAt ℝ (Y i ∘ ψ i) z:=by
    by_cases g:good i
    · exact (pf i g z hz).differentiableAt
    · simp only [ψ,ite_eq_right g,comp_def];exact differentiableAt_const _
  let Q:CenteredOriginalLimitDisk s q b l:=⟨1/4096,by norm_num,ψ,P,
    fun z hz=>analyticAt_const.add ((fa z hz).const_smul (c:=μ⁻¹)),
    fun z hz=>(harmonicAt_const _).add ((fh z hz).const_smul (c:=μ⁻¹)),
    conf,regular,diff,posLim,jetLim⟩

  refine ⟨Q,g,rfl,by simp only [Q,P,f0,smul_zero,add_zero],ag,ng,?_⟩
  intro z hz
  simpa only [(fj z hz).1.fderiv] using dP z hz
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_material_curvature_bounded_below_at_a_regular_moving_mark_yields_a_centered_limit_disk_through_it_with_a_nonzero_gauss_jet
