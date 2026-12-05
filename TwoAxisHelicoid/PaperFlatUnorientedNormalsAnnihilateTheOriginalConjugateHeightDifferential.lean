import TwoAxisHelicoid.PaperContinuousOperatorsWithTwoPossibleNormalLimits
import TwoAxisHelicoid.OneSidedDiskRigidFrame
noncomputable section
namespace TwoAxisHelicoid.Paper
open Matrix Set Filter Function Topology Metric InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace
/-- At a flat regular point the *scaled original* conjugate height has differential
tending jointly to zero through the same plaque, even if its normal changes sign. -/
theorem flat_unoriented_normals_force_joint_decay_of_original_conjugate_height_gradient
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{L:Set E3}{x:E3}(Q:ActualRegularLimitPatch s a l L x)
    {z:ℂ}(hz:z∈ball 0 (1/4096))(small:Tendsto a (l:Filter ℕ) (𝓝 0))(positive:∀i,0<a i)
    (origin:coordinateToEuclidean (Q.position z)≠0)
    {K:Set s.carrier}(ck:IsCompact K)(Y R:s.carrier→Fin 3→ℝ)
    (companion:∀ (p:ℂ→s.carrier)(u:ℂ),p u∉K → DifferentiableAt ℝ (s.position ∘ p) u →
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,
        fderiv ℝ (Y ∘ p) u v = -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖ =
          ‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖)
    (m:E3)(normal:∀ε>0,∃ρ>0,∀ᶠ i in (l:Filter ℕ),∀q:s.carrier,
      dist (a i • coordinateToEuclidean (s.position q)) (coordinateToEuclidean (Q.position z))<ρ →
      ‖coordinateToEuclidean (R q)-m‖<ε ∨ ‖coordinateToEuclidean (R q)+m‖<ε):
    let F:=fun i w=>inner ℝ m (a i • coordinateToEuclidean (Y (Q.parameter i w)))
    ∀ε>0,∀ᶠ k : ℕ × ℂ in ((l:Filter ℕ) ×ˢ 𝓝 z),
      DifferentiableAt ℝ (F k.1) k.2 ∧ ‖fderiv ℝ (F k.1) k.2‖<ε:=by
  intro F ε ep
  let f:=(l:Filter ℕ) ×ˢ 𝓝 z
  let P:=fun i w=>a i • s.position (Q.parameter i w)
  let V:=fun i w=>a i • Y (Q.parameter i w)
  let T:=((innerSL ℝ m).comp coordinateToEuclidean)
  let DP:=ℂ→L[ℝ]RawSpatialCoordinates
  let op:=fun q : E3 × DP =>T.comp (-(rawCrossContinuous (surfaceCartesianEquiv q.1)).comp q.2)
  have C:Continuous op:=by
    have first:Continuous (fun q : E3 × DP =>rawCrossContinuous (surfaceCartesianEquiv q.1)):=
      rawCrossContinuous.continuous.comp (surfaceCartesianEquiv.continuous.comp continuous_fst)
    have pre:Continuous (fun q : E3 × DP =>(rawCrossContinuous (surfaceCartesianEquiv q.1)).comp q.2):=
      (ContinuousLinearMap.compL ℝ ℂ RawSpatialCoordinates RawSpatialCoordinates).continuous₂.comp (first.prodMk continuous_snd)
    exact (ContinuousLinearMap.compL ℝ ℂ RawSpatialCoordinates ℝ).continuous₂.comp (continuous_const.prodMk pre.neg)
  have zero(D:DP):op (m,D)=0:=by
    ext v
    change inner ℝ m (coordinateToEuclidean (-(surfaceCartesianEquiv m ⨯₃ D v)))=0
    rw [map_neg,inner_neg_right,neg_eq_zero]
    calc inner ℝ m (coordinateToEuclidean (surfaceCartesianEquiv m ⨯₃ D v))=
          surfaceCartesianEquiv m ⬝ᵥ (surfaceCartesianEquiv m ⨯₃ D v):=by
            conv_lhs => lhs;rw [←surfaceEuclidean_toCartesian m]
            exact disk_cartesian_inner _ _
         _=0:=dot_self_cross _ _
  have negzero(D:DP):op (-m,D)=0:=by
    have h:=zero D
    ext v
    have hv:=congrArg (fun L:ℂ→L[ℝ]ℝ=>L v) h
    change inner ℝ m (coordinateToEuclidean (-(surfaceCartesianEquiv m ⨯₃ D v)))=0 at hv
    change inner ℝ m (coordinateToEuclidean (-(surfaceCartesianEquiv (-m) ⨯₃ D v)))=0
    simpa only [map_neg,LinearMap.neg_apply,neg_neg,inner_neg_right,neg_eq_zero] using hv
  have pc:Tendsto (fun k:ℕ × ℂ=>P k.1 k.2) f (𝓝 (Q.position z)):=
    locally_uniform_joint_at_regular_point isOpen_ball Q.values hz (Q.analytic z hz).continuousAt
  have xc:Tendsto (fun k:ℕ × ℂ=>a k.1 • coordinateToEuclidean (s.position (Q.parameter k.1 k.2))) f (𝓝 (coordinateToEuclidean (Q.position z))):=by
    simpa only [P,Function.comp_def,map_smul] using coordinateToEuclidean.continuous.continuousAt.tendsto.comp pc
  have dpc:=locally_uniform_joint_at_regular_point isOpen_ball Q.derivatives hz (((Q.analytic z hz).contDiffAt (n:=2)).continuousAt_fderiv (by norm_num))
  let NN:=fun k:ℕ × ℂ=>coordinateToEuclidean (R (Q.parameter k.1 k.2))
  let dP:=fun k:ℕ × ℂ=>fderiv ℝ (P k.1) k.2
  have signs(δ:ℝ)(dp:0<δ):∀ᶠ k in f,dist (NN k) m<δ ∨ dist (NN k) (-m)<δ:=by
    obtain ⟨r,rp,ev⟩:=normal δ dp
    filter_upwards [tendsto_fst.eventually ev,xc (ball_mem_nhds _ rp)] with k con near
    simpa only [NN,dist_eq_norm,sub_neg_eq_add] using con (Q.parameter k.1 k.2) (mem_ball.mp near)
  have opc:=tendsto_of_two_possible_limits_with_a_common_continuous_observation (f:=op) (d:=dP) (n:=NN)
    C.continuousAt C.continuousAt ((negzero _).trans (zero _).symm) signs dpc
  rw [zero] at opc
  have escape:=joint_physical_seeds_escape_compact (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous) ck small origin Q.parameter xc
  have dom:∀ᶠ k : ℕ × ℂ in f,k.2∈ball (0:ℂ) (1/4096):=tendsto_snd.eventually (isOpen_ball.mem_nhds hz)
  filter_upwards [escape,dom,Metric.tendsto_nhds.mp opc ε ep] with k off inside near
  obtain ⟨d,law⟩:=raw_rescaled_end_conjugate_derivative s.position Y R K companion (positive k.1).ne' (Q.parameter k.1) off (Q.differentiable k.1 k.2 inside)
  have eq:fderiv ℝ (V k.1) k.2= -(rawCrossContinuous (R (Q.parameter k.1 k.2))).comp (dP k):=by
    ext1 v;exact (law v).1
  have id:F k.1=T ∘ (V k.1):=funext fun w=>by simp [F,T,V,real_inner_smul_right]
  have hd:=T.hasFDerivAt.comp k.2 d.hasFDerivAt
  rw [id]
  refine ⟨hd.differentiableAt,?_⟩
  rw [hd.fderiv,eq]
  have cart(v:RawSpatialCoordinates):surfaceCartesianEquiv (coordinateToEuclidean v)=v:=rfl
  simpa only [NN,op,cart,dist_zero_right] using near
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.flat_unoriented_normals_force_joint_decay_of_original_conjugate_height_gradient
