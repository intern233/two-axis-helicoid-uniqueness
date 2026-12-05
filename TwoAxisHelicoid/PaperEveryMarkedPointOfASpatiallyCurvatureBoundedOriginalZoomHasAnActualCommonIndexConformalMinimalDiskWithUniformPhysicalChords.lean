import TwoAxisHelicoid.PaperDilationMinimalLimitAlong
import TwoAxisHelicoid.PaperUniformBoundedGaussBilipschitz
import TwoAxisHelicoid.EmbeddedMinimalLimitCompatibility
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- One actual conformal minimal disk of a centered original sequence, with positions and
first derivatives converging along the same filter and the original material indices. -/
structure CenteredOriginalLimitDisk (s:PaperSurface)(q:ℕ→s.carrier)(b:ℕ→ℝ)(l:Ultrafilter ℕ) where
  radius:ℝ
  positive:0<radius
  parameter:ℕ→ℂ→s.carrier
  position:ℂ→Fin 3→ℝ
  analytic:AnalyticOnNhd ℝ position (ball 0 radius)
  harmonic:HarmonicOnNhd position (ball 0 radius)
  conformal:∀z∈ball (0:ℂ) radius,ConformalCoordinateDerivatives position z
  regular:∀z∈ball (0:ℂ) radius,Injective (fderiv ℝ position z)
  differentiable:∀i z,z∈ball (0:ℂ) radius→DifferentiableAt ℝ (centeredCurvatureDilation s.position (q i) (b i) ∘ parameter i) z
  values:TendstoLocallyUniformlyOn (fun i=>centeredCurvatureDilation s.position (q i) (b i) ∘ parameter i) position (l:Filter ℕ) (ball 0 radius)
  derivatives:TendstoLocallyUniformlyOn (fun i=>fderiv ℝ (centeredCurvatureDilation s.position (q i) (b i) ∘ parameter i)) (fderiv ℝ position) (l:Filter ℕ) (ball 0 radius)

/-- Around any supplied material marks in a bounded-curvature unit window, the same
centered original sequence has an embedded analytic minimal disk limit. One absolute
subdisk has lower physical chord distortion at least one quarter and upper distortion
at most twenty on all sufficiently late actual material disks. -/
theorem any_centered_sequence_with_curvature_control_around_prescribed_material_marks_has_a_true_common_index_minimal_disk_with_uniform_physical_chords
    (s:PaperSurface)(l:Ultrafilter ℕ)(q t:ℕ→s.carrier)(b:ℕ→ℝ)(bp:∀i,0<b i)(c:Fin 3→ℝ)
    (hit:Tendsto (fun i=>centeredCurvatureDilation s.position (q i) (b i) (t i)) (l:Filter ℕ) (𝓝 c))
    (bounded:∀ᶠ i in (l:Filter ℕ),∀w:s.carrier,‖coordinateToEuclidean (centeredCurvatureDilation s.position (t i) (b i) w)‖≤1→
      surfaceCurvatureScale (centeredCurvatureDilation s.position (t i) (b i)) w≤2):
    ∃Q:CenteredOriginalLimitDisk s q b l,Q.position 0=c ∧
      (∀x∈closedBall (0:ℂ) Q.radius,∀y∈closedBall (0:ℂ) Q.radius,
        dist x y/4≤dist (coordinateToEuclidean (Q.position x)) (coordinateToEuclidean (Q.position y))) ∧
      ∀ᶠ i in (l:Filter ℕ),Q.parameter i 0=t i ∧ ContinuousOn (Q.parameter i) (closedBall 0 Q.radius) ∧
        ∀x∈closedBall (0:ℂ) Q.radius,∀y∈closedBall (0:ℂ) Q.radius,
          dist (b i • coordinateToEuclidean (s.position (Q.parameter i x))) (b i • coordinateToEuclidean (s.position (Q.parameter i y)))≤20*dist x y:=by
  classical
  let D:=ball (0:ℂ) (1/4096)
  let Y:=fun i=>centeredCurvatureDilation s.position (q i) (b i)
  let good:=fun i=>∀w:s.carrier,‖coordinateToEuclidean (centeredCurvatureDilation s.position (t i) (b i) w)‖≤1→surfaceCurvatureScale (centeredCurvatureDilation s.position (t i) (b i)) w≤2
  have tail:∀ᶠ i in (l:Filter ℕ),good i:=bounded
  obtain ⟨j,hj⟩:=tail.exists
  let τ:=fun i=>if good i then i else j
  have all(i:ℕ):good (τ i):=by dsimp [τ];split <;> assumption
  obtain ⟨φ,G,g,X,jets,x0,_,ax,hx,dx,lim,dlim⟩:=paper_normalized_bounded_dilations_minimal_limit_along s l (b ∘ τ) (fun i=>bp _) (t ∘ τ) all
  let B:=fun i=>centeredCurvatureDilation s.position (t (τ i)) (b (τ i)) ∘ φ i
  let ψ:=fun i=>if good i then φ i else fun _=>q i
  let H:=fun z=>c+X z
  have derivative(z:ℂ)(hz:z∈D):HasFDerivAt H (nullRealDerivative (finiteGaussTriple (g z) 1)) z:=(dx z hz).1.const_add c
  have same(i:ℕ)(hi:good i):Y i ∘ ψ i=fun z=>Y i (t i)+B i z:=by
    funext z
    simp only [Y,B,ψ,τ,ite_eq_left hi,comp_apply,centeredCurvatureDilation,smul_sub]
    abel
  have row(i:ℕ)(hi:good i)(z:ℂ)(hz:z∈D):HasFDerivAt (Y i ∘ ψ i) (nullRealDerivative (finiteGaussTriple (G i z) 1)) z:=by
    rw [same i hi]
    exact ((jets i).2.2.2 z hz).2.const_add _
  have df(i:ℕ)(z:ℂ)(hz:z∈D):DifferentiableAt ℝ (Y i ∘ ψ i) z:=by
    by_cases hi:good i
    · exact (row i hi z hz).differentiableAt
    · simp only [ψ,ite_eq_right hi,comp_def];exact differentiableAt_const _
  have cv:TendstoLocallyUniformlyOn (fun i=>Y i ∘ ψ i) H (l:Filter ℕ) D:=by
    apply ((hit.tendstoUniformlyOn_const D).tendstoLocallyUniformlyOn.add lim).congr_inseparable
    filter_upwards [tail] with i hi z _
    exact Inseparable.of_eq (congrFun (same i hi) z).symm
  have cd:TendstoLocallyUniformlyOn (fun i=>fderiv ℝ (Y i ∘ ψ i)) (fderiv ℝ H) (l:Filter ℕ) D:=by
    apply (dlim.congr_inseparable ?_).congr_right
    · intro z hz;exact (derivative z hz).fderiv.symm
    · filter_upwards [tail] with i hi z hz
      exact Inseparable.of_eq (row i hi z hz).fderiv.symm
  obtain ⟨δ,dp,ds,bi⟩:=bounded_gauss_patches_uniform_bilipschitz_subdisk
  have dsub:closedBall (0:ℂ) δ⊆D:=closedBall_subset_ball ds
  have osub:ball (0:ℂ) δ⊆D:=ball_subset_ball ds.le
  have chords(i:ℕ)(hi:good i)(x:ℂ)(ix:x∈closedBall (0:ℂ) δ)(y:ℂ)(iy:y∈closedBall (0:ℂ) δ):
      dist x y/4≤dist (coordinateToEuclidean (Y i (ψ i x))) (coordinateToEuclidean (Y i (ψ i y))) ∧
      dist (coordinateToEuclidean (Y i (ψ i x))) (coordinateToEuclidean (Y i (ψ i y)))≤20*dist x y:=by
    let J:=coordinateToEuclidean ∘ (Y i ∘ ψ i)
    have der(z:ℂ)(hz:z∈D):HasFDerivAt J (coordinateToEuclidean.comp (nullRealDerivative (finiteGaussTriple (G i z) 1))) z:=coordinateToEuclidean.hasFDerivAt.comp z (row i hi z hz)
    have h:=bi (G i) J 1 zero_lt_one (jets i).2.2.1 (fun z hz=>((jets i).2.2.2 z hz).1) (fun z hz=>by simpa only [one_smul] using der z hz) x ix y iy
    simpa only [mul_one,one_mul,one_div,mul_comm (4:ℝ)⁻¹,div_eq_mul_inv,J,comp_apply] using h
  have inj(z:ℂ)(hz:z∈D):Injective (fderiv ℝ H z):=by
    rw [(derivative z hz).fderiv,←(dx z hz).1.fderiv]
    exact (dx z hz).2.1
  have conf(z:ℂ)(hz:z∈D):ConformalCoordinateDerivatives H z:=by
    have nz:finiteGaussTriple (g z) 1≠0:=by intro zero;have h:=finiteGaussTriple_horizontal (g z) 1;rw [zero] at h;norm_num [nullHorizontalMinus] at h
    obtain ⟨_,aa,bb,ab⟩:=nullRealDerivative_conformal (finiteGaussTriple_null (g z) 1) nz
    rw [conformalCoordinateDerivatives_iff_dot (derivative z hz).differentiableAt,(derivative z hz).fderiv]
    exact ⟨by simpa only [dotProduct,pow_two] using aa.trans bb.symm,by simpa only [dotProduct] using ab⟩
  let Q:CenteredOriginalLimitDisk s q b l:=⟨δ,dp,ψ,H,
    fun z hz=>analyticAt_const.add (ax z (osub hz)),fun z hz=>(harmonicAt_const _).add (hx z (osub hz)),
    fun z hz=>conf z (osub hz),fun z hz=>inj z (osub hz),
    fun i z hz=>df i z (osub hz),cv.mono osub,cd.mono osub⟩
  have physical(z:ℂ)(hz:z∈D):Tendsto (fun i=>coordinateToEuclidean (Y i (ψ i z))) (l:Filter ℕ) (𝓝 (coordinateToEuclidean (H z))):=
    coordinateToEuclidean.continuous.continuousAt.tendsto.comp (cv.tendsto_at hz)
  refine ⟨Q,by simp only [Q,H,x0,add_zero],?_,?_⟩
  · intro x ix y iy
    exact le_of_tendsto_of_tendsto tendsto_const_nhds ((physical x (dsub ix)).dist (physical y (dsub iy))) (tail.mono fun i hi=>(chords i hi x ix y iy).1)
  · filter_upwards [tail] with i hi
    have st:ψ i 0=t i:=by simpa only [ψ,τ,ite_eq_left hi,comp_apply] using (jets i).1
    refine ⟨st,?_,?_⟩
    · apply (centeredCurvatureDilation_closedEmbedding s.closedEmbedding (q i) (bp i)).isEmbedding.continuousOn_iff.mpr
      exact fun z hz=>(df i z (dsub hz)).continuousAt.continuousWithinAt
    · intro x ix y iy
      have d:dist (coordinateToEuclidean (Y i (ψ i x))) (coordinateToEuclidean (Y i (ψ i y)))=
          dist (b i • coordinateToEuclidean (s.position (ψ i x))) (b i • coordinateToEuclidean (s.position (ψ i y))):=by
        simp only [Y,centeredCurvatureDilation,map_smul,map_sub,smul_sub,dist_sub_right]
      exact d ▸ (chords i hi x ix y iy).2
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_centered_sequence_with_curvature_control_around_prescribed_material_marks_has_a_true_common_index_minimal_disk_with_uniform_physical_chords
