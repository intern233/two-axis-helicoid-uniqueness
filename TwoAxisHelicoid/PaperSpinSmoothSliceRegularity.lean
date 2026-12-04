import TwoAxisHelicoid.PaperSpinRegularHeightTransport
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology
open scoped Topology ContDiff Manifold SmoothPlanarSpin
local notation "Rplane" => 𝓘(ℝ,ℂ)
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- Smooth local recovery of a regular original circle preserves
regularity of the transported curve in its actual center charts. -/
theorem spin_regular_transport_by_left_inverse (u v : C(OrientationCircle,Y))
    (sv : ContMDiff 𝓘(ℝ) Rplane 1 (circleRealParameter v))
    {B:Y→Y} (sb : ∀ q,ContMDiffAt Rplane Rplane 1 B (v q))
    (recover : ∀ q,B (v q)=u q) (ru : ∀ t,surfaceCurveVelocity u t≠0) :
    ∀ t,surfaceCurveVelocity v t≠0 := by
  intro t zero
  let p := u (t:OrientationCircle)
  let w := v (t:OrientationCircle)
  let c:=chartAt ℂ w
  let j:=chartAt ℂ p
  let curve := fun r : ℝ=>c (v (r:OrientationCircle))
  let U := fun r : ℝ=>j (u (r:OrientationCircle))
  let A := j ∘ B ∘ c.symm
  have cs := mem_chart_source ℂ w
  have js := mem_chart_source ℂ p
  have c0 : c.symm (c w)=w := c.left_inv cs
  have b0 : B (c.symm (c w))=p := by rw [c0];exact recover (t:OrientationCircle)
  have sA : ContDiffAt ℝ 1 A (c w) := by
    have b : ContMDiffAt Rplane Rplane 1 B (c.symm (c w)) := by rw [c0];exact sb _
    have h : ContMDiffAt Rplane Rplane 1 j (B (c.symm (c w))) := b0 ▸ (smoothSurfaceChart_at p js).of_le (by simp)
    have sbc : ContMDiffAt Rplane Rplane 1 (B ∘ c.symm) (c w) := b.comp (c w) ((smoothSurfaceChartInverse_at w (c.map_source cs)).of_le (by simp))
    exact (h.comp (c w) sbc).contDiffAt
  have sV : ContDiffAt ℝ 1 curve t := (((smoothSurfaceChart_at w cs).of_le (by simp)).comp t (sv t)).contDiffAt
  have v0 : HasDerivAt curve 0 t := by
    change deriv curve t=0 at zero
    exact zero ▸ (sV.differentiableAt one_ne_zero).hasDerivAt
  have eq : U =ᶠ[𝓝 t] A ∘ curve := by
    filter_upwards [(sv t).continuousAt (c.open_source.mem_nhds cs)] with s hs
    change j (u (s:OrientationCircle))=j (B (c.symm (c (v (s:OrientationCircle)))))
    change v (s:OrientationCircle)∈c.source at hs
    rw [c.left_inv hs,recover]
  have der := ((sA.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t v0).congr_of_eventuallyEq eq
  apply ru t
  change deriv U t=0
  exact der.deriv.trans (map_zero _)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_regular_transport_by_left_inverse
