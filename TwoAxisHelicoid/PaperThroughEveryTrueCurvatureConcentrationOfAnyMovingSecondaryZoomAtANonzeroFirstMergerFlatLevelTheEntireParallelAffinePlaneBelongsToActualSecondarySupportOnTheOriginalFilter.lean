import TwoAxisHelicoid.PaperAnAnchoredOriginalGraphRealizesEveryIntermediateSpatialTargetAtItsExactHorizontalProjectionWithAnExplicitVerticalError
import TwoAxisHelicoid.PaperEachTrueSecondarySingularityHasOneSequenceOfMaterialCentersBearingOriginalAlignedMacroscopicSpiralsOfEverySlopeWithVanishingRelativeInnerRadiusAndDivergingRelativeOuterRadius
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold
/-- In any secondary blowup with moving center, every point of the parallel
affine plane through any genuine concentration is attained as a spatial
limit of material of the same original surface on the same filter. -/
theorem the_entire_parallel_affine_plane_through_each_genuine_secondary_curvature_singularity_is_supported_by_actual_original_material_on_the_same_filter
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    {t:ℕ→ℝ}{o:ℕ→E3}(tp:∀ᶠ i in (D.l:Filter ℕ),0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0))(ow:Tendsto o (D.l:Filter ℕ) (𝓝 w))
    {x:E3}(xs:x∈ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ))
    (d:E3)(hd:inner ℝ d n=0):
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let Z:=fun i (q:s.carrier)=>(t i)⁻¹ • (X i q-o i)
    ∀ε>0,∀ᶠ i in (D.l:Filter ℕ),∃q:s.carrier,dist (Z i q) (x+d)<ε := by
  intro X Z ε ep
  obtain ⟨v,vw,all⟩:=every_true_secondary_singularity_has_same_filter_original_cores_with_aligned_macroscopic_graphs_of_all_slopes_and_arbitrarily_many_turns_on_all_secondary_scales D nz wh flat normal tp tz ow xs
  change Tendsto (fun i=>Z i (v i)) (D.l:Filter ℕ) (𝓝 x) at vw
  have near:=Metric.tendsto_nhds.mp vw (ε/2) (half_pos ep)
  by_cases dz:d=0
  · subst d
    filter_upwards [near] with i hit
    exact ⟨v i,by simpa using hit.trans (half_lt_self ep)⟩
  have dp:0<‖d‖:=norm_pos_iff.mpr dz
  have recover(i:ℕ)(pos:0<t i)(q:s.carrier):X i q=o i+t i • Z i q:=by
    dsimp only [Z];rw [smul_smul,mul_inv_cancel₀ pos.ne',one_smul];abel
  let E:=5+2*Real.pi*(24:ℝ)
  have E1:1≤E:=by dsimp [E];linarith only [Real.pi_pos]
  have Epos:0<E:=zero_lt_one.trans_le E1
  let η:=min (1/(2*E)) (ε/(8*(E*‖d‖)))
  have ηp:0<η:=lt_min (by positivity) (by positivity)
  obtain ⟨σ,L,ρ,sp,sm,lp,ρp,ratio,graphs⟩:=all 24 (by norm_num) η ηp
  have sE:σ*E≤1/2:=by
    have b:σ≤1/(2*E):=sm.trans (min_le_left _ _)
    linarith only [(le_div_iff₀ (by positivity:0<2*E)).mp b,show σ*(2*E)=2*(σ*E) by ring]
  have sε:σ*(E*‖d‖)≤ε/8:=by
    have b:σ≤ε/(8*(E*‖d‖)):=sm.trans (min_le_right _ _)
    linarith only [(le_div_iff₀ (by positivity:0<8*(E*‖d‖))).mp b,show σ*(8*(E*‖d‖))=8*(σ*(E*‖d‖)) by ring]
  have s1:σ≤1:=by linarith only [sE,mul_le_mul_of_nonneg_left E1 sp.le]
  have room:Tendsto (fun i=>2*(t i*‖d‖)) (D.l:Filter ℕ) (𝓝 0):=by simpa only [zero_mul,mul_zero] using (tz.mul_const ‖d‖).const_mul 2
  filter_upwards [near,tp,graphs,ratio.eventually_lt_const (half_pos dp),ratio.eventually_lt_const (show 0<ε/(8*E) by positivity),room.eventually_lt_const lp] with i vi tip ⟨G,_,good⟩ thin tiny outside
  let ℓ:=ρ i
  let V:=t i • d
  let r:=‖graphFrameHorizontal G.T V‖
  let b:=G.T (surfaceCartesianEquiv V) 2
  have normV:‖V‖=t i*‖d‖:=by rw [norm_smul,Real.norm_of_nonneg tip.le]
  have ℓp:0<ℓ:=ρp i
  have tilt:=good V (by dsimp only [V];rw [real_inner_smul_left,hd,mul_zero])
  change |b|≤(σ*(4+2*Real.pi*(24:ℝ)))*‖V‖ at tilt
  have halfb:|b|≤‖V‖/2:=by
    have smallcoef:σ*(4+2*Real.pi*(24:ℝ))≤1/2:=by dsimp only [E] at sE;linarith only [sE,sp]
    linarith only [tilt,mul_le_mul_of_nonneg_right smallcoef (norm_nonneg V)]
  have ident:r^2+b^2=‖V‖^2:=graphFrameHorizontal_norm_identity G.T G.graph.orthogonal V
  have hu:r≤‖V‖:=le_of_sq_le_sq (by linarith only [ident,sq_nonneg b]) (norm_nonneg V)
  have hl:‖V‖/2≤r:=by
    have b2:=sq_le_sq₀ (abs_nonneg b) (by positivity : 0≤‖V‖/2) |>.mpr halfb
    rw [sq_abs] at b2
    apply le_of_sq_le_sq _ (norm_nonneg _)
    nlinarith only [ident,b2,sq_nonneg ‖V‖]
  rw [div_lt_iff₀ tip] at thin tiny
  have lr:ℓ≤r:=by rw [normV] at hl;linarith only [thin,hl,show ‖d‖/2*t i=t i*‖d‖/2 by ring]
  have out:2*r<L:=by rw [←normV] at outside;linarith only [hu,outside]
  obtain ⟨u,_,_,_,hit⟩:=an_actual_anchored_original_graph_meets_the_horizontal_projection_of_every_intermediate_spatial_offset_with_explicit_vertical_error s G ℓp (by norm_num) sp.le V lr out
  change dist (X i (G.Ψ u)) (X i (v i)+V)≤3*ℓ+σ*(2*Real.pi*(24:ℝ)*ℓ+r)+|b| at hit
  have a1:(3+σ*(2*Real.pi*(24:ℝ)))*ℓ≤E*ℓ:=by
    apply mul_le_mul_of_nonneg_right _ ℓp.le
    dsimp only [E]
    linarith only [mul_le_mul_of_nonneg_right s1 (show 0≤2*Real.pi*(24:ℝ) by positivity)]
  have a2:E*ℓ<ε/8*t i:=by
    have a:=mul_lt_mul_of_pos_left tiny Epos
    convert a using 1
    field_simp
  have rad:σ*r+|b|≤σ*(E*‖V‖):=by
    dsimp only [E]
    linarith only [tilt,mul_le_mul_of_nonneg_left hu sp.le,show σ*((5+2*Real.pi*(24:ℝ))*‖V‖)=σ*‖V‖+σ*(4+2*Real.pi*(24:ℝ))*‖V‖ by ring]
  have a3:σ*(E*‖V‖)≤ε/8*t i:=by
    rw [normV,show σ*(E*(t i*‖d‖))=σ*(E*‖d‖)*t i by ring]
    exact mul_le_mul_of_nonneg_right sε tip.le
  have original:dist (X i (G.Ψ u)) (X i (v i)+V)<(ε/2)*t i:=by
    linarith only [hit,a1,a2,rad,a3,mul_pos ep tip,
      show 3*ℓ+σ*(2*Real.pi*(24:ℝ)*ℓ+r)=(3+σ*(2*Real.pi*(24:ℝ)))*ℓ+σ*r by ring]
  have scale:dist (X i (G.Ψ u)) (X i (v i)+V)=t i*dist (Z i (G.Ψ u)) (Z i (v i)+d):=by
    rw [recover i tip,recover i tip,add_assoc,show t i • Z i (v i)+V=t i • (Z i (v i)+d) by rw [smul_add],dist_add_left,dist_smul₀,Real.norm_of_nonneg tip.le]
  rw [scale,mul_comm (t i)] at original
  have sec:dist (Z i (G.Ψ u)) (Z i (v i)+d)<ε/2:=(mul_lt_mul_iff_left₀ tip).mp original
  refine ⟨G.Ψ u,(dist_triangle _ (Z i (v i)+d) _).trans_lt ?_⟩
  rw [dist_add_right]
  linarith only [sec,vi]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_entire_parallel_affine_plane_through_each_genuine_secondary_curvature_singularity_is_supported_by_actual_original_material_on_the_same_filter
