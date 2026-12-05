import TwoAxisHelicoid.PaperAUnitNormalCloseToAPairOfPolesHasALocallyConstantSheetSign
import TwoAxisHelicoid.PaperFasterConjugateRenormalizationAnnihilatesEveryRegularMaterialDifferential
noncomputable section
namespace TwoAxisHelicoid.Paper
open Matrix Set Filter Function Topology Metric InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- The planar contribution to the physical conjugate is determined by
the sign of the true normal. This is its residual, tested in direction v. -/
def originalSignedPlaneCompanionRemainder (m v:E3)(a:ℝ)(X Y R:RawSpatialCoordinates):ℝ:=
  ((innerSL ℝ v).comp coordinateToEuclidean)
    (a • Y+originalPoleOrientationSign m (coordinateToEuclidean R) • (rawCrossContinuous (surfaceCartesianEquiv m) (a • X)))

/-- Each component of the signed vector remainder has jointly vanishing
differential on every regular flat leaf, even when the approximating
material sheets have opposite orientations at different dilation indices. -/
theorem signed_original_planar_companion_remainders_have_jointly_vanishing_regular_plaque_differentials
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{L:Set E3}{x:E3}(Q:ActualRegularLimitPatch s a l L x)
    {z:ℂ}(hz:z∈ball 0 (1/4096))(small:Tendsto a (l:Filter ℕ) (𝓝 0))(positive:∀i,0<a i)
    (origin:coordinateToEuclidean (Q.position z)≠0)
    {K:Set s.carrier}(ck:IsCompact K)(Y R:s.carrier→RawSpatialCoordinates)(rc:Continuous (coordinateToEuclidean ∘ R))
    (law:∀ (p:ℂ→s.carrier)(u:ℂ),p u∉K → DifferentiableAt ℝ (s.position ∘ p) u →
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,
        fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖)
    (m v:E3)(unit:‖m‖=1)(normal:∀ε>0,∃ρ>0,∀ᶠ i in (l:Filter ℕ),∀q:s.carrier,
      dist (a i • coordinateToEuclidean (s.position q)) (coordinateToEuclidean (Q.position z))<ρ →
      ‖coordinateToEuclidean (R q)-m‖<ε ∨ ‖coordinateToEuclidean (R q)+m‖<ε):
    let F:=fun i w=>originalSignedPlaneCompanionRemainder m v (a i) (s.position (Q.parameter i w)) (Y (Q.parameter i w)) (R (Q.parameter i w))
    ∀ε>0,∀ᶠ k:ℕ × ℂ in ((l:Filter ℕ) ×ˢ 𝓝 z),
      DifferentiableAt ℝ (F k.1) k.2 ∧ ‖fderiv ℝ (F k.1) k.2‖<ε:=by
  intro F ε ep
  let f:=(l:Filter ℕ) ×ˢ 𝓝 z
  let P:=fun i w=>a i • s.position (Q.parameter i w)
  let V:=fun i w=>a i • Y (Q.parameter i w)
  let N:=fun (k:ℕ × ℂ)=>coordinateToEuclidean (R (Q.parameter k.1 k.2))
  let M:=rawCrossContinuous (surfaceCartesianEquiv m)
  let T:=(innerSL ℝ v).comp coordinateToEuclidean
  let DP:=ℂ→L[ℝ]RawSpatialCoordinates
  let op:=fun q:E3 × DP=>T.comp (-(rawCrossContinuous (surfaceCartesianEquiv q.1)).comp q.2)
  have opc:Continuous op:=by
    have first:Continuous (fun q:E3 × DP=>rawCrossContinuous (surfaceCartesianEquiv q.1)):=
      rawCrossContinuous.continuous.comp (surfaceCartesianEquiv.continuous.comp continuous_fst)
    have pre:Continuous (fun q:E3 × DP=>(rawCrossContinuous (surfaceCartesianEquiv q.1)).comp q.2):=
      (ContinuousLinearMap.compL ℝ ℂ RawSpatialCoordinates RawSpatialCoordinates).continuous₂.comp (first.prodMk continuous_snd)
    exact (ContinuousLinearMap.compL ℝ ℂ RawSpatialCoordinates ℝ).continuous₂.comp (continuous_const.prodMk pre.neg)
  have zero(D:DP):op (0,D)=0:=by simp [op]
  have pc:Tendsto (fun k:ℕ × ℂ=>P k.1 k.2) f (𝓝 (Q.position z)):=
    locally_uniform_joint_at_regular_point isOpen_ball Q.values hz (Q.analytic z hz).continuousAt
  have xc:Tendsto (fun k:ℕ × ℂ=>a k.1 • coordinateToEuclidean (s.position (Q.parameter k.1 k.2))) f (𝓝 (coordinateToEuclidean (Q.position z))):=by
    simpa only [P,Function.comp_def,map_smul] using coordinateToEuclidean.continuous.continuousAt.tendsto.comp pc
  have dpc:=locally_uniform_joint_at_regular_point isOpen_ball Q.derivatives hz (((Q.analytic z hz).contDiffAt (n:=2)).continuousAt_fderiv (by norm_num))
  have signs(δ:ℝ)(dp:0<δ):∀ᶠ k in f,dist (N k) m<δ ∨ dist (N k) (-m)<δ:=by
    obtain ⟨r,rp,ev⟩:=normal δ dp
    filter_upwards [tendsto_fst.eventually ev,xc (ball_mem_nhds _ rp)] with k con near
    simpa only [N,dist_eq_norm,sub_neg_eq_add] using con (Q.parameter k.1 k.2) (mem_ball.mp near)
  obtain ⟨notZero,err⟩:=the_signed_normal_error_vanishes_jointly_at_every_unoriented_pole_limit N m unit signs
  let σ:=fun k=>originalPoleOrientationSign m (N k)
  have result:Tendsto (fun k:ℕ × ℂ=>op (N k-σ k • m,fderiv ℝ (P k.1) k.2)) f (𝓝 0):=by
    simpa only [Function.comp_def,zero] using (opc.tendsto (0,fderiv ℝ Q.position z)).comp (err.prodMk_nhds dpc)
  have off:=joint_physical_seeds_escape_compact (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous) ck small origin Q.parameter xc
  have dom:∀ᶠ k:ℕ × ℂ in f,k.2∈ball (0:ℂ) (1/4096):=tendsto_snd.eventually (isOpen_ball.mem_nhds hz)
  filter_upwards [off,dom,notZero,Metric.tendsto_nhds.mp result ε ep] with k outside inside nz tiny
  let i:=k.1
  let w:=k.2
  have dp:DifferentiableAt ℝ (P i) w:=Q.differentiable i w inside
  obtain ⟨dv,dr⟩:=raw_rescaled_end_conjugate_derivative s.position Y R K law (positive i).ne' (Q.parameter i) outside dp
  have cont:ContinuousAt (Q.parameter i) w:=by
    apply s.closedEmbedding.isInducing.continuousAt_iff.mpr
    have ex:(s.position ∘ Q.parameter i)=(fun u=>(a i)⁻¹ • P i u):=funext fun u=>by
      change s.position (Q.parameter i u)=(a i)⁻¹ • (a i • s.position (Q.parameter i u));rw [inv_smul_smul₀ (positive i).ne']
    rw [ex];exact (continuousAt_const (y:=(a i)⁻¹)).smul dp.continuousAt
  have localSign:=original_pole_orientation_is_locally_constant_where_its_dot_product_is_nonzero (rc.continuousAt.comp cont) m nz
  have patch:(F i)=ᶠ[𝓝 w](fun u=>T (V i u+σ k • (M (P i u)))):=by
    filter_upwards [localSign] with u here
    change T (V i u+originalPoleOrientationSign m (coordinateToEuclidean (R (Q.parameter i u))) • M (P i u))=_
    change originalPoleOrientationSign m (coordinateToEuclidean (R (Q.parameter i u)))=σ k at here
    rw [here]
  have df:=T.hasFDerivAt.comp w (dv.hasFDerivAt.add ((M.hasFDerivAt.comp w dp.hasFDerivAt).const_smul (σ k)))
  have eq:fderiv ℝ (V i) w= -(rawCrossContinuous (R (Q.parameter i w))).comp (fderiv ℝ (P i) w):=by
    ext1 h;exact (dr h).1
  have identity:T.comp (fderiv ℝ (V i) w+σ k • M.comp (fderiv ℝ (P i) w))=
      op (N k-σ k • m,fderiv ℝ (P i) w):=by
    rw [eq]
    ext1 h
    change T (-(rawCrossContinuous (R (Q.parameter i w)) ((fderiv ℝ (P i) w) h))+σ k • (M ((fderiv ℝ (P i) w) h)))=
      T (-(rawCrossContinuous (surfaceCartesianEquiv (N k-σ k • m)) ((fderiv ℝ (P i) w) h)))
    congr 1
    rw [map_sub,map_smul,map_sub,map_smul,_root_.sub_apply,_root_.smul_apply]
    change -rawCrossContinuous (R (Q.parameter i w)) _+σ k • (M _)= -(rawCrossContinuous (R (Q.parameter i w)) _-σ k • (M _))
    abel
  have fit:HasFDerivAt (F i) (op (N k-σ k • m,fderiv ℝ (P i) w)) w:=identity ▸ df.congr_of_eventuallyEq patch
  exact ⟨fit.differentiableAt,by rw [fit.fderiv];simpa only [dist_zero_right] using tiny⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.signed_original_planar_companion_remainders_have_jointly_vanishing_regular_plaque_differentials

