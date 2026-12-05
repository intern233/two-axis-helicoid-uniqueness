import TwoAxisHelicoid.PaperSingleTangentGraphInducedArea
import TwoAxisHelicoid.PaperSingleTangentGraphUniqueNearest
import TwoAxisHelicoid.PaperRawNormalWithHarmonicAreaCharts
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology MeasureTheory Manifold
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
/-- Small full ambient balls at all points of any specified compact
material set have a single absolute area coefficient. The allowed radius
may depend on the set. Embeddedness excludes additional material sheets. -/
theorem PaperSurface.small_whole_physical_balls_have_a_universal_quadratic_area_bound_uniformly_on_each_compact_set
    (s:PaperSurface):
    let X:=coordinateToEuclidean ∘ s.position
    ∃C>0,∀K:Set s.carrier,IsCompact K→∃t>0,∀p∈K,∀r:ℝ,0 < r → r < t →
      s.physicalRiemannianArea (X ⁻¹' ball (X p) r)≤ENNReal.ofReal (C*r^2):=by
  intro X
  let _ : MeasurableSpace s.carrier:=borel s.carrier
  let _ : BorelSpace s.carrier:=⟨rfl⟩
  let _:=s.physical_sigmaCompactSpace
  let H:=modelHaar (E:=ℂ)
  let h:ℝ:=Measure.addHaarScalarFactor H volume
  let B:=ENNReal.ofReal (4/h)*H (ball (0:ℂ) 1)
  have finite:B≠⊤:=ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ball_lt_top.ne)
  let C:=B.toReal+1
  have cc:0<C:=by dsimp [C];positivity
  refine ⟨C,cc,?_⟩
  intro K compact
  let goal:=fun T:Set s.carrier=>∃t>0,∀p∈T,∀r:ℝ,0 < r → r < t →
    s.physicalRiemannianArea (X ⁻¹' ball (X p) r)≤ENNReal.ofReal (C*r^2)
  change goal K
  refine compact.induction_on (p:=goal) ?_ ?_ ?_ ?_
  · exact ⟨1,zero_lt_one,fun _ h=>h.elim⟩
  · rintro T U sub ⟨t,tp,bound⟩
    exact ⟨t,tp,fun p hp=>bound p (sub hp)⟩
  · rintro T U ⟨t,tp,b₁⟩ ⟨u,up,b₂⟩
    exact ⟨min t u,lt_min tp up,fun p mem r rp small=>mem.elim (fun hp=>b₁ p hp r rp (small.trans_le (min_le_left _ _))) (fun hp=>b₂ p hp r rp (small.trans_le (min_le_right _ _)))⟩
  intro p _
  have emb:IsClosedEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  have ck:=emb.isProperMap.isCompact_preimage (isCompact_closedBall (X p) 1)
  obtain ⟨b,bnd⟩:=ck.bddAbove_image (surfaceCurvatureScale_continuous s.regular_charts s.minimal).continuousOn
  let b':=max b 1
  have bp:0<b':=zero_lt_one.trans_le (le_max_right _ _)
  let d:=min (1/8) (1/(32*b'))
  have dp:0<d:=lt_min (by norm_num) (by positivity)
  have bd:d*(32*b')≤1:=(le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨N,nc,unit,orth,_⟩:=s.raw_normal_with_physical_harmonic_parameters
  obtain ⟨G⟩:=minimal_curvature_ball_uniform_tangent_graph s.closedEmbedding s.regular_charts s.minimal nc unit orth p bp.le dp
    (show 4*d≤1 by linarith only [min_le_left (1/8:ℝ) (1/(32*b'))]) (by nlinarith only [bd])
    (fun q hq=>(bnd (mem_image_of_mem _ (show q∈X ⁻¹' closedBall (X p) 1 from hq))).trans (le_max_left _ _))
  have G1:UniformTangentGraph (fun q=> (1:ℝ) • s.position q) N p b' d:=by simpa only [one_smul] using G
  obtain ⟨Φ,fn,dom⟩:=actual_single_tangent_graph_is_partial_diffeomorphism (a:=1) zero_lt_one G1 (unit p)
  have center:Φ 0=p:=by rw [show Φ 0=G1.complexParameter (unit p) 0 from congrFun fn 0,G1.complexParameter_zero]
  have ps:p∈Φ.target:=by rw [←center];exact Φ.map_source (dom ▸ mem_ball_self dp)
  have nh:Φ.target∈comap X (𝓝 (X p)):=by rw [←emb.isEmbedding.nhds_eq_comap];exact Φ.open_target.mem_nhds ps
  obtain ⟨V,nb,sub⟩:=mem_comap.mp nh
  obtain ⟨t,tp,tv⟩:=Metric.mem_nhds_iff.mp nb
  let U:=X ⁻¹' ball (X p) (t/2)
  have near:U∈𝓝[K] p:=mem_nhdsWithin_of_mem_nhds (emb.continuous.continuousAt (ball_mem_nhds _ (half_pos tp)))
  refine ⟨U,near,t/2,half_pos tp,?_⟩
  intro q hq r rp rt
  have localChart(w:s.carrier)(hw:dist (X w) (X p)<t):w∈Φ.target:=sub (tv (mem_ball.mpr hw))
  have qd:dist (X q) (X p)<t/2:=hq
  have qs:=localChart q (qd.trans (half_lt_self tp))
  let z:=Φ.symm q
  let A:Set ℂ:=ball z r ∩ ball 0 d
  have inside:X ⁻¹' ball (X q) r⊆G1.complexParameter (unit p) '' A:=by
    intro w hw
    have dw:dist (X w) (X q)<r:=hw
    have ws:=localChart w ((dist_triangle _ _ _).trans_lt (by linarith))
    let y:=Φ.symm w
    have zd:z∈ball (0:ℂ) d:=dom ▸ Φ.map_target qs
    have yd:y∈ball (0:ℂ) d:=dom ▸ Φ.map_target ws
    have prev(w:s.carrier)(hw:w∈Φ.target):G1.complexParameter (unit p) (Φ.symm w)=w:=by rw [←fn];exact Φ.right_inv hw
    have dwy:= (actual_tangent_graph_chord_and_quadratic_remainder G1 (unit p) bp.le zd yd).1
    have pos(w:s.carrier)(hw:w∈Φ.target):G1.complexPosition (unit p) (Φ.symm w)=X w:=by
      change coordinateToEuclidean ((1:ℝ) • s.position (G1.complexParameter (unit p) (Φ.symm w)))=X w
      rw [prev w hw,one_smul];rfl
    rw [show G1.complexPosition (unit p) y=X w from pos _ ws,show G1.complexPosition (unit p) z=X q from pos _ qs,←dist_eq_norm,←dist_eq_norm] at dwy
    exact ⟨y,⟨dwy.trans_lt dw,yd⟩,prev w ws⟩
  have area:=rescaled_single_tangent_graph_riemannian_area_bound (a:=1) zero_lt_one G1 (unit p)
    (isOpen_ball.inter isOpen_ball).measurableSet (show A⊆ball 0 d from inter_subset_right)
  simp only [ENNReal.ofReal_one,one_pow,one_mul] at area
  calc
    _≤_:= (measure_mono inside).trans area
    _≤ENNReal.ofReal (4/h)*H (ball z r):=mul_le_mul_of_nonneg_left (measure_mono inter_subset_left) bot_le
    _=B*ENNReal.ofReal (r^2):=by rw [H.addHaar_ball_of_pos z rp,Complex.finrank_real_complex];dsimp [B];ac_rfl
    _≤ENNReal.ofReal (C*r^2):=by
      rw [ENNReal.ofReal_mul cc.le,←ENNReal.ofReal_toReal finite]
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by dsimp [C];linarith)) bot_le
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.PaperSurface.small_whole_physical_balls_have_a_universal_quadratic_area_bound_uniformly_on_each_compact_set
