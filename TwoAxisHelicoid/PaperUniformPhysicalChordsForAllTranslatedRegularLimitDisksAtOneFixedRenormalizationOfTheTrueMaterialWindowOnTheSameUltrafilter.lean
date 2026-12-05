import TwoAxisHelicoid.PaperEventualControlOfNormalizedOriginalMaterialBallsOnAnyUltrafilterProducesActualUniformlyBilipschitzCenteredHarmonicLimitDisksWithTheOriginalIndicesAndCOneJets
import TwoAxisHelicoid.PaperEveryMarkedPointOfASpatiallyCurvatureBoundedOriginalZoomHasAnActualCommonIndexConformalMinimalDiskWithUniformPhysicalChords
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold
/-- The size and chord constants of a translated regular limit disk are
uniform for all material marks in the same controlled spatial window. -/
theorem every_regular_moving_material_mark_in_one_fixed_normalization_has_a_centered_original_limit_disk_with_the_same_physical_chord_radius_and_constants :
    ∃δ>0,δ<1/4096 ∧ ∀(s:PaperSurface)(l:Ultrafilter ℕ)(q p:ℕ→s.carrier)(b:ℕ→ℝ)(μ:ℝ),0<μ →
    let Y:=fun i=>centeredCurvatureDilation s.position (q i) (b i)
    let X:=fun i=>centeredCurvatureDilation s.position (p i) (μ*b i)
    ∀{c:Fin 3→ℝ},Tendsto (fun i=>Y i (p i)) (l:Filter ℕ) (𝓝 c) →
    (∀ᶠ i in (l:Filter ℕ),0<b i ∧ ∀z:s.carrier,‖coordinateToEuclidean (X i z)‖≤1 → surfaceCurvatureScale (X i) z≤2) →
    ∃Q:CenteredOriginalLimitDisk s q b l,Q.radius=1/4096 ∧ Q.position 0=c ∧
      (∀u∈closedBall (0:ℂ) δ,∀v∈closedBall (0:ℂ) δ,
        μ⁻¹*(dist u v/4)≤dist (coordinateToEuclidean (Q.position u)) (coordinateToEuclidean (Q.position v)) ∧
        dist (coordinateToEuclidean (Q.position u)) (coordinateToEuclidean (Q.position v))≤μ⁻¹*(20*dist u v)) ∧
      ∀ᶠ i in (l:Filter ℕ),Q.parameter i 0=p i ∧ InjOn (Q.parameter i) (ball 0 Q.radius) ∧
        ∀u∈closedBall (0:ℂ) δ,∀v∈closedBall (0:ℂ) δ,
          μ⁻¹*(dist u v/4)≤dist (coordinateToEuclidean (Y i (Q.parameter i u))) (coordinateToEuclidean (Y i (Q.parameter i v))) ∧
          dist (coordinateToEuclidean (Y i (Q.parameter i u))) (coordinateToEuclidean (Y i (Q.parameter i v)))≤μ⁻¹*(20*dist u v) := by
  classical
  obtain ⟨δ,dp,dr,make⟩:=on_every_fixed_ultrafilter_eventually_controlled_centered_original_curvature_balls_have_true_harmonic_immersed_limits_with_uniform_bilipschitz_subdisks_and_original_material_jets
  refine ⟨δ,dp,dr,?_⟩
  intro s l q p b μ mp Y X c center bounds
  let U:=ball (0:ℂ) (1/4096)
  obtain ⟨φ,F,f0,fa,fh,fj,row,lim,dlim,chords⟩:=make s l (fun i=>μ*b i) p (bounds.mono fun i h=>⟨mul_pos mp h.1,h.2⟩)
  let good:=fun i=>φ i 0=p i ∧ InjOn (φ i) U ∧ ∀z∈U,DifferentiableAt ℝ (X i ∘ φ i) z
  have frequent:∀ᶠ i in (l:Filter ℕ),good i:=row.mono fun i d=>⟨d.1,d.2.1,d.2.2.1⟩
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
    obtain ⟨eq,orth⟩:=(conformalCoordinateDerivatives_iff_dot (fa z hz).differentiableAt).mp (fj z hz).1
    simp only [_root_.smul_apply,smul_dotProduct,dotProduct_smul,smul_eq_mul]
    exact ⟨by rw [eq],by rw [orth];ring⟩
  have regular(z:ℂ)(hz:z∈U):Injective (fderiv ℝ P z):=by
    rw [(dP z hz).fderiv];intro x y eq;exact (fj z hz).2.1 ((smul_right_injective _ (inv_ne_zero mp.ne')) eq)
  have diff(i:ℕ)(z:ℂ)(hz:z∈U):DifferentiableAt ℝ (Y i ∘ ψ i) z:=by
    by_cases g:good i
    · exact (pf i g z hz).differentiableAt
    · simp only [ψ,ite_eq_right g,comp_def];exact differentiableAt_const _
  let Q:CenteredOriginalLimitDisk s q b l:=⟨1/4096,by norm_num,ψ,P,
    fun z hz=>analyticAt_const.add ((fa z hz).const_smul (c:=μ⁻¹)),
    fun z hz=>(harmonicAt_const _).add ((fh z hz).const_smul (c:=μ⁻¹)),
    conf,regular,diff,posLim,jetLim⟩
  have ip:0≤μ⁻¹:=(inv_pos.mpr mp).le
  have metric(c A B:Fin 3→ℝ):dist (coordinateToEuclidean (c+μ⁻¹ • A)) (coordinateToEuclidean (c+μ⁻¹ • B))=
      μ⁻¹*dist (coordinateToEuclidean A) (coordinateToEuclidean B):=by rw [map_add,map_add,map_smul,map_smul,dist_add_left,dist_smul₀,Real.norm_of_nonneg ip]
  refine ⟨Q,rfl,by simp only [Q,P,f0,smul_zero,add_zero],?_,?_⟩
  · intro u hu v hv
    change _≤dist (coordinateToEuclidean (c+μ⁻¹ • F u)) (coordinateToEuclidean (c+μ⁻¹ • F v)) ∧ _≤_
    rw [metric]
    exact ⟨mul_le_mul_of_nonneg_left (chords u hu v hv).1 ip,mul_le_mul_of_nonneg_left (chords u hu v hv).2 ip⟩
  · filter_upwards [frequent,row] with i g data
    change ψ i 0=p i ∧ InjOn (ψ i) U ∧ _
    rw [show ψ i=φ i from ite_eq_left g]
    refine ⟨g.1,g.2.1,?_⟩
    intro u hu v hv
    change _ ≤ dist (coordinateToEuclidean (Y i (ψ i u))) (coordinateToEuclidean (Y i (ψ i v))) ∧ dist (coordinateToEuclidean (Y i (ψ i u))) (coordinateToEuclidean (Y i (ψ i v))) ≤ _
    rw [show ψ i=φ i from ite_eq_left g,recoverPoint i (φ i u),recoverPoint i (φ i v),metric]
    exact ⟨mul_le_mul_of_nonneg_left (data.2.2.2 u hu v hv).1 ip,mul_le_mul_of_nonneg_left (data.2.2.2 u hu v hv).2 ip⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_regular_moving_material_mark_in_one_fixed_normalization_has_a_centered_original_limit_disk_with_the_same_physical_chord_radius_and_constants
