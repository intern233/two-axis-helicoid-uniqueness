import TwoAxisHelicoid.PaperEverySmallPositiveConicalAnnulusAboveANonzeroFirstMergerSingularityContainsACompactIntrinsicBallWithUniformlyPositiveOriginalCurvatureMass
set_option maxHeartbeats 700000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle MeasureTheory InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace


theorem the_true_original_curvature_mass_in_every_truncation_of_one_fixed_positive_solid_cone_at_a_nonzero_first_merger_flat_singularity_diverges_on_the_original_filter :
    ∃A>0,∀{s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3},w≠0→w∈D.P→inner ℝ w n=0→IsFlatBlowdownPlane D.atlas n 0→
    ∀{ν:E3→E3},IsGeometricUnitNormalField s.image ν→
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let h:=fun i (q:s.carrier)=>inner ℝ n (X i q-w)
    let g:=s.physicalInducedMetric
    let μ:=s.physicalRiemannianArea
    ∀R>0,let K:=fun i=>{q:s.carrier|dist (X i q) w≤R ∧ dist (X i q) w≤A*h i q}
      Tendsto (fun i=>∫ q in K i,-2*surfaceGaussianCurvature g q ∂μ) (D.l:Filter ℕ) atTop := by
  classical
  obtain ⟨C,cp,all⟩:=every_sufficiently_small_fixed_positive_conical_height_annulus_at_a_nonzero_primary_flat_level_singularity_has_an_actual_compact_intrinsic_ball_of_definite_curvature_mass
  refine ⟨8*C,mul_pos (by norm_num) cp,?_⟩
  intro s core a D w n nz ws wh flat ν normal X h g μ R rp K
  obtain ⟨ρ,rpos,e,ep,ann⟩:=all D nz ws wh flat normal
  let _:=s.physical_sigmaCompactSpace
  let _ :MeasurableSpace s.carrier:=borel s.carrier
  let _ :BorelSpace s.carrier:=⟨rfl⟩
  let _ :IsFiniteMeasureOnCompacts μ:=riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I:=𝓘(ℝ,ℂ)) (M:=s.carrier) g
  let F:=fun q:s.carrier=> -2*surfaceGaussianCurvature g q
  have fc:Continuous F:=continuous_const.mul (surfaceGaussianCurvature_continuous g)
  have fn(q:s.carrier):0≤F q:=mul_nonneg_of_nonpos_of_nonpos (by norm_num) (minimal_nonpos_curv_gaussian g s.smooth (fun _ _ _=>rfl) s.regular_charts s.minimal q)
  have prop(i:ℕ):IsProperMap (X i):=(Homeomorph.smulOfNeZero (a i) (D.marks.positive i).ne').isProperMap.comp (surfaceCartesianEquiv.symm.toHomeomorph.isProperMap.comp s.closedEmbedding.isProperMap)
  have hc(i:ℕ):Continuous (h i):=continuous_const.inner ((prop i).continuous.sub continuous_const)
  have co(i:ℕ):IsCompact (K i):=by
    apply ((prop i).isCompact_preimage (isCompact_closedBall w R)).of_isClosed_subset
    · exact (isClosed_le ((prop i).continuous.dist continuous_const) continuous_const).inter (isClosed_le ((prop i).continuous.dist continuous_const) (continuous_const.mul (hc i)))
    · intro z hz
      exact mem_closedBall.mpr hz.1
  let G:=fun i (t:ℝ)=>K i ∩ {q:s.carrier|h i q≤4*t}
  have gc(i:ℕ)(t:ℝ):IsCompact (G i t):=(co i).inter_right (isClosed_le (hc i) continuous_const)
  have integral(i:ℕ)(t:ℝ):IntegrableOn F (G i t) μ:=fc.continuousOn.integrableOn_compact (gc i t)
  have many(N:ℕ):∀t>0,t<ρ→C*t<R→∀ᶠ i in (D.l:Filter ℕ),(N:ℝ)*e≤∫ z in G i t,F z ∂μ:=by
    induction N with
    | zero =>
      intro t _ _ _
      exact Eventually.of_forall (fun i=>by simpa only [Nat.cast_zero,zero_mul] using setIntegral_nonneg (s:=G i t) (μ:=μ) (gc i t).measurableSet (fun x _=>fn x))
    | succ N ih =>
      intro t tp tr limit
      have pr:0<t/64:=by positivity
      have smaller:t/64<t:=by linarith
      have smallG(i:ℕ):G i (t/64)⊆G i t:=fun z hz=>⟨hz.1,hz.2.trans (show 4*(t/64)≤4*t by linarith only [smaller])⟩
      filter_upwards [ann t tp tr,ih (t/64) pr (smaller.trans tr) ((mul_lt_mul_of_pos_left smaller cp).trans limit)] with i ⟨B,bc,inside,mass⟩ old
      have subset:B⊆G i t:=by
        intro z hz
        obtain ⟨rad,_,hi,cone⟩:=inside z hz
        exact ⟨⟨rad.trans limit.le,cone⟩,hi.le⟩
      have separate:Disjoint (G i (t/64)) B:=Set.disjoint_left.mpr (by
        intro z rz bz
        have small:h i z≤4*(t/64):=rz.2
        have big: t/8<h i z:=(inside z bz).2.1
        linarith)
      have join:=setIntegral_union separate bc.measurableSet (integral i (t/64)) (fc.continuousOn.integrableOn_compact (μ:=μ) bc)
      have mono: (∫ z in G i (t/64) ∪ B,F z ∂μ)≤∫z in G i t,F z ∂μ:=setIntegral_mono_set (integral i t) (Eventually.of_forall fn) (Eventually.of_forall (union_subset (smallG i) subset))
      rw [join] at mono
      change e≤∫z in B,F z ∂μ at mass
      rw [Nat.cast_succ,add_mul,one_mul]
      linarith only [old,mass,mono]
  let t:=min (ρ/2) (R/(2*C))
  have tp:0<t:=lt_min (half_pos rpos) (div_pos rp (mul_pos (by norm_num) cp))
  have tr:t<ρ:=(min_le_left _ _).trans_lt (half_lt_self rpos)
  have rad:C*t<R:=by
    have small: t*(2*C)≤R:=(le_div_iff₀ (mul_pos (by norm_num) cp)).mp (min_le_right _ _)
    linarith only [small,rp]
  apply Filter.tendsto_atTop.mpr
  intro H
  obtain ⟨N,hn⟩:=exists_nat_gt (H/e)
  have bound:H<(N:ℝ)*e:=(div_lt_iff₀ ep).mp hn
  filter_upwards [many N t tp tr rad] with i enough
  exact bound.le.trans (enough.trans (setIntegral_mono_set (fc.continuousOn.integrableOn_compact (μ:=μ) (co i)) (Eventually.of_forall fn) (Eventually.of_forall inter_subset_left)))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_true_original_curvature_mass_in_every_truncation_of_one_fixed_positive_solid_cone_at_a_nonzero_first_merger_flat_singularity_diverges_on_the_original_filter
