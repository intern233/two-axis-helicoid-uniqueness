import TwoAxisHelicoid.PaperSpinRoundCircle
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Complex
open scoped Topology ContDiff Manifold SmoothPlanarSpin
local notation "Rplane" => 𝓘(ℝ,ℂ)
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- The full preimage of a round circle under a smooth disk chart comes
with a concrete embedded regular parametrization. -/
theorem spin_embedded_coordinate_circle (c : PartialDiffeomorph Rplane Rplane Y ℂ ∞)
    {r:ℝ} (rp:0<r) (ins:sphere (0:ℂ) r⊆c.target) :
    ∃ u : SpinEmbeddedCircle Y, (∀ q, u.curve.map q∈c.source ∧ c (u.curve.map q)=spinRoundCircleMap r q) ∧
      range u.curve.map=c.source ∩ c ⁻¹' sphere (0:ℂ) r := by
  obtain ⟨inj,onto,smooth,speed⟩ := spinRoundCircleMap_properties r rp
  have target (q:OrientationCircle) : spinRoundCircleMap r q∈c.target := ins (onto ▸ mem_range_self q)
  let v : C(OrientationCircle,Y) := ⟨fun q=>c.symm (spinRoundCircleMap r q),c.toOpenPartialHomeomorph.symm.continuousOn.comp_continuous
    (spinRoundCircleMap r).continuous target⟩
  have vs (q:OrientationCircle) : v q∈c.source := c.map_target (target q)
  have recovered (q:OrientationCircle) : c (v q)=spinRoundCircleMap r q := c.right_inv (target q)
  have sv : ContMDiff 𝓘(ℝ) Rplane ∞ (circleRealParameter v) := by
    intro t
    have cs := (c.contMDiffOn_invFun _ (target (t:OrientationCircle))).contMDiffAt (c.open_target.mem_nhds (target (t:OrientationCircle)))
    exact ContMDiffAt.comp (g:=c.symm) (f:=fun t:ℝ=>spinRoundCircleMap r (t:OrientationCircle)) t cs smooth.contMDiff.contMDiffAt
  have reg (t:ℝ) : surfaceCurveVelocity v t≠0 := by
    intro zero
    let w:=v (t:OrientationCircle)
    let p:=chartAt ℂ w
    let U:=fun x:ℝ=>p (v (x:OrientationCircle))
    have ws := mem_chart_source ℂ w
    have dp := p.left_inv ws
    let A:=c ∘ p.symm
    have dA : ContDiffAt ℝ ∞ A (p w) := by
      have cs : ContMDiffAt Rplane Rplane ∞ c (p.symm (p w)) := by
        rw [dp];exact (c.contMDiffOn_toFun w (vs _)).contMDiffAt (c.open_source.mem_nhds (vs _))
      exact (cs.comp (p w) (smoothSurfaceChartInverse_at w (p.map_source ws))).contDiffAt
    have dU : ContDiffAt ℝ ∞ U t := ((smoothSurfaceChart_at w ws).comp t (sv t)).contDiffAt
    change deriv U t=0 at zero
    have du : HasDerivAt U 0 t := zero ▸ (dU.differentiableAt (by simp)).hasDerivAt
    have germ : (fun x:ℝ=>spinRoundCircleMap r (x:OrientationCircle)) =ᶠ[𝓝 t] A ∘ U := by
      filter_upwards [(sv t).continuousAt (p.open_source.mem_nhds ws)] with x atx
      change v (x:OrientationCircle)∈p.source at atx
      change spinRoundCircleMap r (x:OrientationCircle)=c (p.symm (p (v (x:OrientationCircle))))
      rw [p.left_inv atx,recovered]
    have dz := ((dA.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t du).congr_of_eventuallyEq germ
    exact speed t (dz.deriv.trans (map_zero _))
  let u : SpinEmbeddedCircle Y := ⟨⟨v,sv.of_le (by simp),reg⟩,sv,fun {q t} eq=>inj ((recovered q).symm.trans ((congrArg c eq).trans (recovered t)))⟩
  refine ⟨u,fun q=>⟨vs q,recovered q⟩,?_⟩
  ext y
  constructor
  · rintro ⟨q,rfl⟩
    refine ⟨vs q,?_⟩
    change c (v q)∈sphere 0 r
    rw [recovered,←onto]
    exact mem_range_self q
  · rintro ⟨ys,im⟩
    obtain ⟨q,hit⟩ := (show c y∈range (spinRoundCircleMap r) from onto ▸ im)
    exact ⟨q,c.toOpenPartialHomeomorph.injOn (vs q) ys ((recovered q).trans hit)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_embedded_coordinate_circle
