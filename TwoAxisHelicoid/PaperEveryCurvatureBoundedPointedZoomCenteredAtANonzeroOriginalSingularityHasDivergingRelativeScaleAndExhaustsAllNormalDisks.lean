import TwoAxisHelicoid.PaperEveryNonzeroOriginalSingularityHasAPointedBlowupWhoseEntireSpatialSupportIsProperlyParametrizedByOneWholeGeodesicPlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Analysis

/-- Any bounded-curvature zoom whose centers approach a genuine singularity is infinitely
finer than its parent scale. If the singularity is nonzero, its normal disks exhaust the
whole parameter plane in these finer units. -/
theorem curvature_control_in_a_unit_pointed_window_at_a_nonzero_original_singularity_forces_scale_separation_and_exhaustion_by_normal_balls
    (s:PaperSurface){a:ℕ→ℝ}(ap:∀i,0<a i)(shr:Tendsto a atTop (𝓝 0))(z:E3)(nz:z≠0)
    (sing:∀V∈𝓝 z,∀H:ℝ,∀ᶠ i in atTop,∃w:s.carrier,a i • coordinateToEuclidean (s.position w)∈V ∧
      H<surfaceCurvatureScale (fun p=>a i • s.position p) w)
    (q:ℕ→s.carrier)(hit:Tendsto (fun i=>a i • coordinateToEuclidean (s.position (q i))) atTop (𝓝 z))
    (b:ℕ→ℝ)(bp:∀i,0<b i)
    (bounded:∀ᶠ i in atTop,∀w:s.carrier,‖b i • (coordinateToEuclidean (s.position w)-coordinateToEuclidean (s.position (q i)))‖<1 →
      surfaceCurvatureScale (fun p=>b i • (s.position p-s.position (q i))) w≤2):
    Tendsto (fun i=>b i/a i) atTop atTop ∧
    ∀R>0,∀ᶠ i in atTop,IsNormalIntrinsicBall s.physicalInducedMetric (q i) (R/b i):=by
  let X:=coordinateToEuclidean ∘ s.position
  let c:=fun i=>b i/a i
  have cp(i:ℕ):0<c i:=div_pos (bp i) (ap i)
  have cg:Tendsto c atTop atTop:=by
    apply Filter.tendsto_atTop.mpr
    intro M
    let C:=max M 1
    have cp':0<C:=zero_lt_one.trans_le (le_max_right _ _)
    let r:=1/(4*C)
    have rp:0<r:=by dsimp [r];positivity
    filter_upwards [bounded,hit.eventually (ball_mem_nhds z rp),sing (ball z r) (ball_mem_nhds z rp) (2*C)] with i good near bad
    obtain ⟨w,hw,cur⟩:=bad
    by_contra! small
    have cm:c i≤C:=small.le.trans (le_max_left _ _)
    have gap:dist (a i • X w) (a i • X (q i))<2*r:=by
      have tri:=dist_triangle_right (a i • X w) (a i • X (q i)) z
      have ww:dist (a i • X w) z<r:=mem_ball.mp hw
      have qq:dist (a i • X (q i)) z<r:=near
      linarith only [tri,ww,qq]
    have radius:‖b i • (X w-X (q i))‖<1:=by
      have scale:b i=c i*a i:=(div_mul_cancel₀ _ (ap i).ne').symm
      rw [scale,←smul_smul,norm_smul,Real.norm_of_nonneg (cp i).le,smul_sub,←dist_eq_norm]
      calc
        _ < c i*(2*r):=mul_lt_mul_of_pos_left gap (cp i)
        _ ≤ C*(2*r):=mul_le_mul_of_nonneg_right cm (by positivity)
        _ < 1:=by dsimp only [r];field_simp;linarith
    have low:=good w radius
    rw [positive_surface_dilation_curvature s.regular_charts s.minimal (bp i) (s.position (q i)),div_le_iff₀ (bp i)] at low
    have raw:=positive_surface_dilation_curvature s.regular_charts s.minimal (ap i) 0 w
    simp only [sub_zero] at raw
    rw [raw,lt_div_iff₀ (ap i)] at cur
    change b i/a i≤C at cm
    rw [div_le_iff₀ (ap i)] at cm
    linarith only [low,cur,cm,mul_assoc (2:ℝ) C (a i)]
  refine ⟨cg,?_⟩
  obtain ⟨B,_,all⟩:=every_original_ball_up_to_the_ambient_distance_from_the_fixed_genus_core_is_a_normal_intrinsic_ball s
  intro R rp
  have sm:Tendsto (fun i=>a i*B+R/c i) atTop (𝓝 0):=by
    simpa only [zero_mul,add_zero] using (shr.mul_const B).add (tendsto_const_nhds.div_atTop cg)
  filter_upwards [sm.eventually_lt hit.norm (norm_pos_iff.mpr nz)] with i room
  apply all (q i) (R/b i) (div_pos rp (bp i))
  apply (mul_le_mul_iff_right₀ (ap i)).mp
  change a i*B+R/c i<‖a i • X (q i)‖ at room
  rw [norm_smul,Real.norm_of_nonneg (ap _).le] at room
  rw [mul_add,show a i*(R/b i)=R/c i by dsimp only [c];field_simp [(bp i).ne',(ap i).ne']]
  exact room.le
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.curvature_control_in_a_unit_pointed_window_at_a_nonzero_original_singularity_forces_scale_separation_and_exhaustion_by_normal_balls
