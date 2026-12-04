import TwoAxisHelicoid.PaperSpinSmoothSegmentTangent
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Function Bundle Manifold CategoryTheory
open scoped Topology ContDiff Manifold
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

omit [IsManifold 𝓘(ℂ) ω Y] in
theorem spin_germ_tangent_shift {f g:ℝ→Y} {t:ℝ} {r:ℝ→ℝ} (d:HasDerivAt r 1 t)
    (hf:SmoothRegularSurfaceGerm f t) (hg:SmoothRegularSurfaceGerm g (r t))
    (eq:f=ᶠ[𝓝 t] g ∘ r) : smoothCurveGermTangent f t hf=smoothCurveGermTangent g (r t) hg :=by
  have at0:f t=g (r t):=eq.self_of_nhds
  apply Subtype.ext
  refine Bundle.TotalSpace.ext at0 ?_
  apply heq_of_eq
  change deriv (chartAt ℂ (f t) ∘ f) t=deriv (chartAt ℂ (g (r t)) ∘ g) (r t)
  rw [at0]
  let c:=chartAt ℂ (g (r t))
  have sc:ContDiffAt ℝ ∞ (c ∘ g) (r t):=(contMDiffAt_iff_target.mp hg.smooth).2.contDiffAt
  have ident:c ∘ f=ᶠ[𝓝 t] (c ∘ g) ∘ r:=eq.fun_comp c
  have v:=((sc.differentiableAt (by simp)).hasDerivAt.scomp t d).deriv
  change deriv (c ∘ f) t=deriv (c ∘ g) (r t)
  rw [ident.deriv_eq,v,one_smul]

namespace SpinSmoothSegment
theorem joined_tangent_edge (P Q:SpinSmoothSegment Y) (m:P.Matches Q):
    (P.join Q m).tangentEdge=P.tangentEdge+Q.tangentEdge := by
  let T:=P.join Q m
  have size:T.duration=P.duration+Q.duration:=rfl
  change affineCurveEdge T.tangentExtension 0 T.duration=_
  rw [affineCurveEdge_join T.tangentExtension 0 P.duration T.duration]
  congr 1
  · apply generalPathEdgeClass_congr_points
    intro v
    rw [affineCurveSegment_apply,affineCurveSegment_apply]
    simp only [mul_zero,zero_add]
    let t:=v.val*P.duration
    have hp:t∈Icc 0 P.duration:=⟨mul_nonneg v.2.1 P.positive.le,mul_le_of_le_one_left P.positive.le v.2.2⟩
    have ht:t∈Icc 0 T.duration:=⟨hp.1,by rw [size];linarith [hp.2,Q.positive]⟩
    change T.tangentExtension t=P.tangentExtension t
    rw [T.tangent_on_interval _ ht,P.tangent_on_interval _ hp]
    exact spin_germ_tangent_shift (r:=id) (hasDerivAt_id t) _ _ (P.concat_germ_left Q m hp.2)
  · apply generalPathEdgeClass_congr_points
    intro v
    rw [affineCurveSegment_apply,affineCurveSegment_apply]
    simp only [mul_zero,zero_add]
    let t:=v.val*Q.duration
    have hp:t∈Icc 0 Q.duration:=⟨mul_nonneg v.2.1 Q.positive.le,mul_le_of_le_one_left Q.positive.le v.2.2⟩
    let tau:=P.duration+t
    have expr:(1-v.val)*P.duration+v.val*T.duration=tau:=by rw [size];dsimp [tau,t];ring
    have shift:tau-P.duration=t:=by dsimp [tau];ring
    have ht:tau∈Icc 0 T.duration:=⟨by dsimp [tau];linarith [P.positive,hp.1],by rw [size];dsimp [tau];linarith [hp.2]⟩
    rw [expr]
    change T.tangentExtension tau=Q.tangentExtension t
    rw [←shift,Q.tangent_on_interval _ (shift ▸ hp),T.tangent_on_interval _ ht]
    exact spin_germ_tangent_shift (r:=fun z:ℝ=>z-P.duration) ((hasDerivAt_id tau).sub_const _) _ _ (P.concat_germ_right Q m (by dsimp [tau];linarith [hp.1]))
end SpinSmoothSegment
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinSmoothSegment.joined_tangent_edge
