import TwoAxisHelicoid.FiniteExponentialMetric
import TwoAxisHelicoid.InjectiveLocalPartialChart
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.ChartDistance.FirstExit

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]

omit [T2Space M] in
/-- Gauss's lemma gives the actual radial lower bound for curve length,
without installing an ambient distance or completeness on the surface. -/
theorem radial_norm_le_actual_curve_length
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M)
    {η : ℝ → ℂ} {a b : ℝ} (hab : a≤b) (start : η a=0)
    (smooth : ContDiffOn ℝ 1 η (Icc a b))
    (domain : ∀ t∈Icc a b,normalFrame g p (η t)∈expDomain g p) :
    ENNReal.ofReal ‖η b‖≤riemannianCurveELength g (framedExpMap g p ∘ η) a b := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) := ⟨g.toRiemannianMetric⟩
  have metricNorm (x : M) (v : TangentSpace 𝓘(ℝ,ℂ) x) :
      ‖v‖ₑ=ENNReal.ofReal (Real.sqrt (g.inner x v v)) := by
    rw [←ofReal_norm,norm_eq_sqrt_real_inner]
    rfl
  rw [riemannianCurveELength_eq_pathELength]
  exact norm_le_pathELength_framedExpMap g metricNorm p hab start smooth domain

/-- A path starting at the center and shorter than the normal radius
cannot leave the corresponding exponential ball. The argument uses
actual Gauss radial length and the first exit of that same path. -/
theorem mapsTo_normal_ball_of_short_curve
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M)
    (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞)
    (same : (Φ : ℂ → M)=framedExpMap g p)
    {R : ℝ} (positiveR : 0<R) (source : closedBall (0:ℂ) R ⊆ Φ.source)
    (domain : ∀ z∈closedBall (0:ℂ) R,normalFrame g p z∈expDomain g p)
    {γ : ℝ → M} {b : ℝ}
    (smooth : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) 1 γ (Icc 0 b))
    (start : γ 0=p)
    (short : riemannianCurveELength g γ 0 b<ENNReal.ofReal R) :
    MapsTo γ (Icc 0 b) (framedExpMap g p '' ball (0:ℂ) R) := by
  let U := Φ '' ball (0:ℂ) R
  let K := Φ '' closedBall (0:ℂ) R
  have sub : ball (0:ℂ) R ⊆ Φ.source := ball_subset_closedBall.trans source
  have openU : IsOpen U := Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_ball sub
  have closedK : IsClosed K :=
    ((isCompact_closedBall (0:ℂ) R).image_of_continuousOn (Φ.contMDiffOn_toFun.continuousOn.mono source)).isClosed
  have UK : U ⊆ K := image_mono ball_subset_closedBall
  have center : Φ (0:ℂ)=p := by rw [same,framedExpMap_apply,map_zero,expMap_zero]
  have leftInverse {z : ℂ} (hz : z∈Φ.source) : Φ.symm (Φ z)=z := Φ.left_inv' hz
  have rightInverse {y : M} (hy : y∈Φ.target) : Φ (Φ.symm y)=y := Φ.right_inv' hy
  have atStart : γ 0∈U := by rw [start,←center]; exact mem_image_of_mem Φ (mem_ball_self positiveR)
  intro q hq
  rw [←same]
  by_contra outside
  have qpos : 0<q := lt_of_le_of_ne hq.1 (by intro heq; exact outside (heq ▸ atStart))
  obtain ⟨t,ht,before,frontier⟩ := exists_first_exit_frontier_of_not_mem_interior qpos
    (smooth.continuousOn.mono (Icc_subset_Icc le_rfl hq.2))
    (openU.interior_eq ▸ atStart) (by simpa only [openU.interior_eq] using outside)
  have beforeU (s : ℝ) (hs : s∈Ico 0 t) : γ s∈U := by
    simpa only [openU.interior_eq] using before s hs
  have inK : γ t∈K := closure_minimal UK closedK (frontier_subset_closure frontier)
  have notU : γ t∉U := by simpa only [openU.interior_eq] using frontier.2
  obtain ⟨z,hz,endpoint⟩ := inK
  have normZ : ‖z‖=R := by
    have le : ‖z‖≤R := mem_closedBall_zero_iff.mp hz
    have ge : R≤‖z‖ := le_of_not_gt (fun h => notU ⟨z,mem_ball_zero_iff.mpr h,endpoint⟩)
    exact le_antisymm le ge
  have maps : MapsTo γ (Icc 0 t) Φ.target := by
    intro s hs
    by_cases equal : s=t
    · exact equal ▸ endpoint ▸ Φ.map_source (source hz)
    · obtain ⟨w,hw,hpoint⟩ := beforeU s ⟨hs.1,lt_of_le_of_ne hs.2 equal⟩
      exact hpoint ▸ Φ.map_source (sub hw)
  let η := (Φ.symm : M → ℂ) ∘ γ
  have smoothη : ContDiffOn ℝ 1 η (Icc 0 t) :=
    contMDiffOn_iff_contDiffOn.mp ((Φ.contMDiffOn_invFun.of_le (by simp)).comp
      (smooth.mono (Icc_subset_Icc le_rfl (ht.2.trans hq.2))) maps)
  have inverseStart : η 0=0 := by
    change Φ.symm (γ 0)=0
    rw [start,←center,leftInverse (source (mem_closedBall_self positiveR.le))]
  have within (s : ℝ) (hs : s∈Icc 0 t) : η s∈closedBall (0:ℂ) R := by
    by_cases equal : s=t
    · change Φ.symm (γ s)∈closedBall (0:ℂ) R
      rw [equal,←endpoint,leftInverse (source hz)]
      exact hz
    · obtain ⟨w,hw,hpoint⟩ := beforeU s ⟨hs.1,lt_of_le_of_ne hs.2 equal⟩
      change Φ.symm (γ s)∈closedBall (0:ℂ) R
      rw [←hpoint,leftInverse (sub hw)]
      exact ball_subset_closedBall hw
  have radial := radial_norm_le_actual_curve_length g p ht.1.le inverseStart smoothη
    (fun s hs => domain _ (within s hs))
  have endpointInverse : η t=z := by
    change Φ.symm (γ t)=z
    rw [←endpoint,leftInverse (source hz)]
  rw [endpointInverse,normZ] at radial
  have lengthSame : riemannianCurveELength g (framedExpMap g p ∘ η) 0 t=
      riemannianCurveELength g γ 0 t := by
    let : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) := ⟨g.toRiemannianMetric⟩
    rw [riemannianCurveELength_eq_pathELength,riemannianCurveELength_eq_pathELength]
    apply Manifold.pathELength_congr
    intro s hs
    change framedExpMap g p (Φ.symm (γ s))=γ s
    rw [←same,rightInverse (maps hs)]
  rw [lengthSame] at radial
  have prefixBound : riemannianCurveELength g γ 0 t≤riemannianCurveELength g γ 0 b :=
    lintegral_mono' (Measure.restrict_mono_set volume
      (Icc_subset_Icc le_rfl (ht.2.trans hq.2))) (fun _ => le_rfl)
  exact (not_lt_of_ge (radial.trans prefixBound)) short

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.mapsTo_normal_ball_of_short_curve
