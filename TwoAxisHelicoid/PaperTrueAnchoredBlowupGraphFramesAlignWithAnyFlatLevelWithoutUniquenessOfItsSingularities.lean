import TwoAxisHelicoid.PaperEveryUniformCurvatureBallOnAnArbitraryFlatBlowdownLevelHasTheCorrectOriginalNormal
import TwoAxisHelicoid.PaperEveryPointOfTheIntermediateRingOfAnActualAnchoredMultigraphHasOneUniformAmbientCurvatureBall
import TwoAxisHelicoid.PaperAnchoredMultigraphEstimatesHoldOnAnyPrescribedInteriorTestingAnnulus
import TwoAxisHelicoid.PaperCrossingOrOneSidednessControlsEveryAnchoredMacroscopicGraphFrame
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex Metric InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold
/-- Every uniformly macroscopic true anchored graph near any nonzero point
of a flat level has the correct frame in the small-slope limit. The raw
singular set on the level may have arbitrarily many points. -/
theorem all_original_anchored_macroscopic_graphs_have_the_same_horizontal_tangent_plane_at_every_nonzero_point_of_a_true_flat_level :
    ∃τ:ℝ,0<τ ∧ τ≤1/2 ∧
    ∀(s:PaperSurface){N:E3→E3}(_normal:IsGeometricUnitNormalField s.image N)
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}(_finer:(l:Filter ℕ)≤atTop)
    {S P:Set E3}(A:BlowdownRegularAtlas s a l S P)
    (_sing:∀x∈S,∀V∈𝓝 x,∀K:ℝ,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V ∧ K<surfaceCurvatureScale (fun p=>a i • s.position p) q)
    (_regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (_hits:∀x∈P,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (_miss:∀x∉P,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {z m:E3}{c:ℝ}(_nz:z≠0)(_level:inner ℝ z m=c)(_flat:IsFlatBlowdownPlane A m c)
    {L σ:ℝ}(_outer:0<L)(_slope:0<σ)(_small:σ≤τ){n:ℕ}(_turns:2≤n),
    Tendsto a atTop (𝓝 0) → ∃δ>0,∀ᶠ i in (l:Filter ℕ),∀(q:s.carrier){ℓ b:ℝ},0<ℓ → ℓ<δ →
      dist (a i • coordinateToEuclidean (s.position q)) z≤δ →
      ∀G:OriginalAnchoredBlowupGraph (fun p=>a i • coordinateToEuclidean (s.position p))
        (fun p=>a i • s.position p) q ℓ L n σ b,
      ‖graphFrameHorizontal G.T m‖≤σ*(4+2*Real.pi*(n:ℝ)) ∧ ∀v:E3,inner ℝ v m=0 → |G.T (surfaceCartesianEquiv v) 2| ≤ (σ*(4+2*Real.pi*(n:ℝ)))*‖v‖:=by
  obtain ⟨η,Q,ep,es,qp,material⟩:=every_test_ring_point_of_an_anchored_original_graph_controls_curvature_on_a_whole_material_ball
  refine ⟨η/32,by positivity,by linarith,?_⟩
  intro s N normal a l finer S P A sing regular hits miss z m c nz level flat L σ outer slope small n turns shr
  let R:=min (L/16) (‖z‖/(32*(Q+1)))
  let r:=R/2
  have zn:=norm_pos_iff.mpr nz
  have Rp:0<R:=lt_min (div_pos outer (by norm_num)) (div_pos zn (by positivity))
  have Rcap:R≤L/16:=min_le_left _ _
  have Rz: R*(32*(Q+1))≤‖z‖:=(le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have rp:0<r:=half_pos Rp
  have rel:r*2=R:=by dsimp [r];ring
  have wid:r<R:=half_lt_self Rp
  have full:R<L:=by linarith
  have turns1:1≤n:=by omega
  obtain ⟨γ,gp,gr,gσ,rings⟩:=original_anchored_graph_estimates_at_any_prescribed_interior_testing_scale L R σ n Rp full slope turns1
  obtain ⟨B,bp,bounds⟩:=material s
  let M:=4+2*Real.pi*(n:ℝ)
  have mp:0<M:=by dsimp [M];positivity
  let δ:=min γ (min (η*(r/2)/M) (‖z‖/4))
  have δp:0<δ:=lt_min gp (lt_min (div_pos (mul_pos ep (half_pos rp)) mp) (by positivity))
  have δγ:δ≤γ:=min_le_left _ _
  have δm:δ*M≤η*(r/2):=(le_div_iff₀ mp).mp ((min_le_right _ _).trans (min_le_left _ _))
  have δz:δ≤‖z‖/4:=(min_le_right _ _).trans (min_le_right _ _)
  let K:= closedBall z (3*R) ∩ {x:E3|inner ℝ x m=c}
  have compact:IsCompact K:=(isCompact_closedBall _ _).inter_right (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
  obtain ⟨U,_,into,control⟩:=compact_portions_of_any_true_flat_level_control_normals_of_all_samples_with_a_uniform_curvature_ball
    s normal finer A sing regular hits miss flat compact (fun _ h=>h.2) slope (show 0<η*r/8 by positivity) (2/(η*r))
  have smallA:∀ᶠ i in (l:Filter ℕ),a i*B<‖z‖/4:=finer ((shr.mul_const B).eventually_lt_const (by rw [zero_mul];positivity))
  refine ⟨δ,δp,?_⟩
  filter_upwards [control,smallA] with i fixed ai
  intro q ℓ b lp tiny near G
  let X:=fun p:s.carrier=>a i • coordinateToEuclidean (s.position p)
  obtain ⟨sub,⟨w₀,seed⟩,all⟩:=rings s (a i) q lp (tiny.trans_le δγ) G
  have hc:|inner ℝ (X q) m-c|≤σ*R:=by
    rw [←level,←inner_sub_left]
    have d:=abs_real_inner_le_norm (X q-z) m
    rw [flat.1,mul_one] at d
    exact d.trans ((near.trans δγ).trans gσ)
  have localN(w:ℂ)(hw:w∈almostFlatLogRegion r R G.α n)(hit:inner ℝ (X (G.Ψ w)) m=c):
      let nx:=N (coordinateToEuclidean (s.position (G.Ψ w)))
      ‖nx-m‖≤σ ∨ ‖nx+m‖≤σ:=by
    obtain ⟨low,high,hh⟩:=all w hw
    have shal:|G.u w|≤η*r/8:=by nlinarith only [hh,mul_le_mul_of_nonneg_right small Rp.le,rel,congrArg (fun a:ℝ=>η*a) rel]
    have ur:|G.u w|≤r:=by nlinarith only [shal,mul_le_mul_of_nonneg_right es rp.le,rp]
    let d:=dist (X (G.Ψ w)) (X q)
    have sq:d^2=(Real.exp w.re)^2+(G.u w)^2:=original_graph_distance_squared_from_its_center G (sub hw)
    have dlow:r≤d:=low.trans (le_of_sq_le_sq (by nlinarith only [sq,sq_nonneg (G.u w)]) dist_nonneg)
    have dhigh:d≤3*r:=by
      apply le_of_sq_le_sq _ (by positivity)
      have us:|G.u w|^2≤r^2:=(sq_le_sq₀ (abs_nonneg _) rp.le).mpr ur
      rw [sq_abs] at us
      have rs:(Real.exp w.re)^2≤R^2:=(sq_le_sq₀ (Real.exp_pos _).le Rp.le).mpr high
      rw [←rel] at rs
      nlinarith only [sq,us,rs,sq_nonneg r]
    have inK:X (G.Ψ w)∈K:=⟨mem_closedBall.mpr (by linarith only [dist_triangle (X (G.Ψ w)) (X q) z,near,δγ,gr,dhigh,rel,rp]),hit⟩
    have normz:‖z‖≤dist (X q) z+‖X q‖:=by simpa only [dist_zero_right,dist_comm z (X q)] using dist_triangle z (X q) 0
    have room:a i*B+4*(Q+1)*r≤‖X q‖:=by
      rw [←rel] at Rz
      nlinarith only [ai,near,δz,normz,Rz,mul_nonneg (add_pos qp zero_lt_one).le rp.le]
    have pos:=bounds (a i) (A.positive i) q G w (sub hw) turns lp slope.le (by linarith:σ≤η) rp
      (by linarith:8*r<L) ((mul_le_mul_of_nonneg_right tiny.le mp.le).trans δm |> fun e=>by simpa only [mul_comm ℓ M] using e) dlow dhigh shal room
    exact (fixed (G.Ψ w) (into inK) pos).imp le_of_lt le_of_lt
  have tilt:=original_macroscopic_graph_ring_has_small_tilt_from_normal_control_on_its_level normal (A.positive i) G rp wid turns1 slope.le sub flat.1 localN seed
  have seedHeight:|G.u w₀|≤2*σ*R:=(all w₀ seed).2.2
  have cost:(|G.u w₀|+|inner ℝ (X q) m-c|)/R≤3*σ:=(div_le_iff₀ Rp).mpr (by nlinarith only [seedHeight,hc])
  have pos:0≤2*Real.pi*(n:ℝ)*σ:=by positivity
  have cap:‖graphFrameHorizontal G.T m‖≤σ*(4+2*Real.pi*(n:ℝ)):=tilt.trans (max_le (by nlinarith only [pos,slope]) (by dsimp only [X] at cost;nlinarith only [cost]))
  refine ⟨cap,?_⟩
  intro v hv
  exact (graph_frame_vertical_component_of_horizontal_vector G.T G.graph.orthogonal flat.1 v hv).trans (mul_le_mul_of_nonneg_right cap (norm_nonneg _))

theorem all_original_anchored_macroscopic_graphs_align_at_every_nonzero_point_of_any_true_flat_level :
    ∃τ:ℝ,0<τ ∧ τ≤1/2 ∧
    ∀(s:PaperSurface){N:E3→E3}(_normal:IsGeometricUnitNormalField s.image N)
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}(_finer:(l:Filter ℕ)≤atTop)
    {S P:Set E3}(A:BlowdownRegularAtlas s a l S P)
    (_sing:∀x∈S,∀V∈𝓝 x,∀K:ℝ,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V ∧ K<surfaceCurvatureScale (fun p=>a i • s.position p) q)
    (_regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (_hits:∀x∈P,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (_miss:∀x∉P,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {z m:E3}{c:ℝ}(_nz:z≠0)(_level:inner ℝ z m=c)(_flat:IsFlatBlowdownPlane A m c)
    {L σ:ℝ}(_outer:0<L)(_slope:0<σ)(_small:σ≤τ){n:ℕ}(_turns:2≤n),
    Tendsto a atTop (𝓝 0) → ∃δ>0,∀ᶠ i in (l:Filter ℕ),∀(q:s.carrier){ℓ b:ℝ},0<ℓ → ℓ<δ →
      dist (a i • coordinateToEuclidean (s.position q)) z≤δ →
      ∀G:OriginalAnchoredBlowupGraph (fun p=>a i • coordinateToEuclidean (s.position p))
        (fun p=>a i • s.position p) q ℓ L n σ b,
      ∀v:E3,inner ℝ v m=0 → |G.T (surfaceCartesianEquiv v) 2| ≤ (σ*(4+2*Real.pi*(n:ℝ)))*‖v‖:=by
  obtain ⟨τ,tp,ts,all⟩:=all_original_anchored_macroscopic_graphs_have_the_same_horizontal_tangent_plane_at_every_nonzero_point_of_a_true_flat_level
  refine ⟨τ,tp,ts,?_⟩
  intro s N normal a l finer S P A sing regular hits miss z m c nz level flat L σ lp sp small n turns shr
  obtain ⟨δ,dp,con⟩:=all s normal finer A sing regular hits miss nz level flat lp sp small turns shr
  refine ⟨δ,dp,con.mono ?_⟩
  intro i ci q ℓ b ep tiny near G
  exact (ci q ep tiny near G).2
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_original_anchored_macroscopic_graphs_have_the_same_horizontal_tangent_plane_at_every_nonzero_point_of_a_true_flat_level
#print axioms TwoAxisHelicoid.Paper.all_original_anchored_macroscopic_graphs_align_at_every_nonzero_point_of_any_true_flat_level
