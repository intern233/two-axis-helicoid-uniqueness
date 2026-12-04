import TwoAxisHelicoid.PaperSpinLevelArcTangents
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Bundle Manifold Complex SmoothPlanarSpin Metric
open scoped Topology ContDiff Manifold SmoothPlanarSpin
local notation "Rplane" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

def spinSaddleDiagonal (t:ℝ):ℂ := (t:ℂ)*(1+I)
theorem spin_saddle_diagonal_jet (t:ℝ):ContDiff ℝ ∞ spinSaddleDiagonal ∧
    HasDerivAt spinSaddleDiagonal spinSaddleDiagonalDirection.val t ∧
    (spinSaddleDiagonal t).re=t ∧ (spinSaddleDiagonal t).im=t := by
  refine ⟨Complex.ofRealCLM.contDiff.mul contDiff_const,?_,?_,?_⟩
  · have dr:HasDerivAt (fun x:ℝ=>(x:ℂ)) 1 t := by simpa only [ofReal_one] using (hasDerivAt_id' t).ofReal_comp
    have dh:=dr.mul_const (1+I)
    rw [one_mul] at dh
    exact dh
  · simp [spinSaddleDiagonal]
  · simp [spinSaddleDiagonal]

theorem spin_two_diagonal_arc_lifts_have_same_orientation (c:PartialDiffeomorph Rplane Rplane Y ℂ ∞)
    [PreconnectedSpace c.target] (u:SpinEmbeddedCircle Y) {r h s ℓ:ℝ} (rp:0<r) (sn:s≠0)
    (f:Y→ℝ) (sf:ContMDiff Rplane 𝓘(ℝ) ∞ f) (level:∀q,f (u.curve.map q)=ℓ) (reg:∀q,spinSurfaceRegularAt f (u.curve.map q))
    (t₁:spinSaddleDiagonal r∈c.target) (t₂: -(spinSaddleDiagonal r)∈c.target)
    (m₁:f ∘ c.symm =ᶠ[𝓝 (spinSaddleDiagonal r)] (fun w=>h+s*(w.re^2-w.im^2)))
    (m₂:f ∘ c.symm =ᶠ[𝓝 (-(spinSaddleDiagonal r))] (fun w=>h+s*(w.re^2-w.im^2)))
    {g k:ℝ→ℝ} (sg:ContDiffAt ℝ ∞ g r) (sk:ContDiffAt ℝ ∞ k r)
    (same₁:circleRealParameter u.curve.map ∘ g =ᶠ[𝓝 r] c.symm ∘ spinSaddleDiagonal)
    (same₂:circleRealParameter u.curve.map ∘ k =ᶠ[𝓝 r] c.symm ∘ fun t=> -(spinSaddleDiagonal t)) :
    0<deriv g r*deriv k r := by
  let v:=spinSaddleDiagonalDirection
  let z₁:c.target:=⟨_,t₁⟩
  let z₂:c.target:=⟨_,t₂⟩
  let v':PuncturedComplexSpinFiber:=⟨-v.val,neg_ne_zero.mpr v.2⟩
  obtain ⟨sm,dh,xr,yi⟩:=spin_saddle_diagonal_jet r
  have E₁:=spin_circle_chart_arc_normal_evaluation c u sg sm.contDiffAt t₁ v dh.deriv same₁ f
  have E₂:=spin_circle_chart_arc_normal_evaluation c u sk sm.neg.contDiffAt t₂ v' dh.neg.deriv same₂ f
  let e (q:OrientationCircle):=spinLevelNormalEvaluation f (spinEmbeddedCircleTangentMap u q)
  let K (z:c.target) (w:PuncturedComplexSpinFiber):=spinLevelNormalEvaluation f (spinCoordinateTangentInsertion c (z,w))
  change deriv g r*e (g r:OrientationCircle)=K z₁ v at E₁
  change deriv k r*e (k r:OrientationCircle)=K z₂ v' at E₂
  have neg:K z₂ v'= -(K z₂ v):=by
    let D:ℂ→L[ℝ]ℝ:=mfderiv Rplane 𝓘(ℝ) f (c.symm z₂.val)
    let A:ℂ→L[ℝ]ℂ:=(spinCoordinateTangentLinear c z₂).toContinuousLinearMap
    change D (I*A (-v.val))= -(D (I*A v.val))
    rw [map_neg,mul_neg,map_neg]
  have sameside:=spin_saddle_diagonal_matching_signs c z₁ z₂ rp sn xr yi (by change (-(spinSaddleDiagonal r)).re= -r;rw [neg_re,xr])
    (by change (-(spinSaddleDiagonal r)).im= -r;rw [neg_im,yi]) f sf m₁ m₂
  change 0<K z₁ v* -(K z₂ v) at sameside
  rw [←neg,←E₁,←E₂,mul_mul_mul_comm] at sameside
  have pos:0<e (g r:OrientationCircle)*e (k r:OrientationCircle) := by
    rcases spin_regular_level_circle_coorientation sf u level reg with plus|minus
    · exact mul_pos (plus _) (plus _)
    · exact mul_pos_of_neg_of_neg (minus _) (minus _)
  exact pos_of_mul_pos_left sameside pos.le
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_two_diagonal_arc_lifts_have_same_orientation
