import TwoAxisHelicoid.PhysicalCylinderSections
import TwoAxisHelicoid.EssentialAnnularBoundary
import TwoAxisHelicoid.GeometricEndFromHorizontalTangent

namespace TwoAxisHelicoid
open Complex Set Filter Metric Topology
open scoped Topology Manifold ContDiff

/-- The boundary sections are peripheral in the end parameter. The
annular deformation starts on a puncture circle and its outer edge runs
on the four actual sections. The parameter along the four edges is
allowed to vary continuously. -/
structure PunctureCylinderCollar (Y : ℂ → Fin 3 → ℝ) (U : Set ℂ)
    extends PhysicalCylinderSections Y U where
  collar : C(unitInterval × unitInterval,ℂ)
  avoids : ∀ q, collar q≠0
  base : ℂ
  turn : ℂ
  base_ne : base≠0
  turn_ne : turn≠0
  round : ∀ s : unitInterval, collar (0,s)=base*exp (turn*((s:ℝ):ℂ))
  seam : ∀ y : unitInterval, collar (y,1)=collar (y,0)
  edge : C(unitInterval,unitInterval × unitInterval)
  edgeClosed : edge 1=edge 0
  trace : ∀ s : unitInterval,
    ((edge s).2=0 ∧ collar (1,s)=cap false ((edge s).1:ℝ)) ∨
    ((edge s).2=1 ∧ collar (1,s)=cap true ((edge s).1:ℝ)) ∨
    ((edge s).1=0 ∧ collar (1,s)=left (edge s).2) ∨
    ((edge s).1=1 ∧ collar (1,s)=right (edge s).2)

/-- The essential coordinate loop and the closed logarithm of its actual
horizontal tangent are both constructed from the measured sections and
their annular collar. -/
theorem PunctureCylinderCollar.peripheral_log {Y : ℂ → Fin 3 → ℝ} {U : Set ℂ}
    (A : PunctureCylinderCollar Y U) (embedded : InjOn Y U)
    (patch : ∀ z∈U, ContDiffAt ℝ 2 Y z ∧ Function.Injective (fderiv ℝ Y z) ∧
      ComplexNull (immersionComplexCoefficient Y z) ∧ immersionComplexCoefficient Y z 2≠0) :
    ∃ p : C(unitInterval,ℂ), p 1=p 0 ∧ (∀ s, p s∈U) ∧
      (¬∃ k : C(unitInterval,ℂ), (∀ s, exp (k s)=p s) ∧ k 1=k 0) ∧
      ∃ L : C(unitInterval,ℂ), (∀ s, exp (L s)=horizontalLevelDirection Y (p s)) ∧ L 1=L 0 := by
  obtain ⟨F,horiz,vert⟩ := physical_cylinder_boundary_field embedded patch A.toPhysicalCylinderSections
  let p : C(unitInterval,ℂ) := ⟨fun s => A.collar (1,s),A.collar.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let L := F.comp A.edge
  have essential := (annular_collar_coordinate_increment A.collar A.avoids A.base_ne A.turn_ne A.round A.seam).2
  have actual (s : unitInterval) : p s∈U ∧ exp (L s)=horizontalLevelDirection Y (p s) := by
    let q := A.edge s
    have eval : L s=F (q.1,q.2) := rfl
    change A.collar (1,s)∈U ∧ exp (L s)=_
    rw [eval]
    rcases A.trace s with ⟨side,atP⟩|⟨side,atP⟩|⟨side,atP⟩|⟨side,atP⟩
    · change q.2=0 at side
      change A.collar (1,s)=A.cap false (q.1:ℝ) at atP
      change _ ∧ exp (F (q.1,q.2))=horizontalLevelDirection Y (A.collar (1,s))
      rw [side,atP]
      exact ⟨A.capIn false q.1 q.1.2,(horiz q.1).1⟩
    · change q.2=1 at side
      change A.collar (1,s)=A.cap true (q.1:ℝ) at atP
      change _ ∧ exp (F (q.1,q.2))=horizontalLevelDirection Y (A.collar (1,s))
      rw [side,atP]
      exact ⟨A.capIn true q.1 q.1.2,(horiz q.1).2⟩
    · change q.1=0 at side
      change A.collar (1,s)=A.left q.2 at atP
      change _ ∧ exp (F (q.1,q.2))=horizontalLevelDirection Y (A.collar (1,s))
      rw [side,atP]
      exact ⟨A.leftIn q.2,(vert q.2).1⟩
    · change q.1=1 at side
      change A.collar (1,s)=A.right q.2 at atP
      change _ ∧ exp (F (q.1,q.2))=horizontalLevelDirection Y (A.collar (1,s))
      rw [side,atP]
      exact ⟨A.rightIn q.2,(vert q.2).2⟩
  exact ⟨p,A.seam 1,fun s => (actual s).1,essential,L,fun s => (actual s).2,congrArg F A.edgeClosed⟩

/-- The exterior-coordinate and holomorphic differential conclusions of
Proposition 2.1 in the frame of the two measured double poles. The end
input is a supply of peripheral physical cylinder sections. No signed
divisor count or winding assumption on the Gauss map is required. -/
theorem embedded_double_poles_and_cylinders_give_end {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M]
    [NoncompactSpace M] (X : M → Fin 3 → ℝ) (closed : IsClosedEmbedding X)
    (charts : ∀ e∈atlas ℂ M, HarmonicImmersionChart X e) (A : GeometricDoublePoleEnd X)
    (cylinders : ∀ r : ℝ, 0<r → Nonempty (PunctureCylinderCollar (X ∘ A.endChart.coord.symm) {z : ℂ | 0<‖z‖ ∧ ‖z‖<r})) :
    ∃ D : GeometricExteriorCoordinate X, D.correction 0=0 ∧ ∃ Q : ℂ → ℂ, AnalyticAt ℂ Q 0 ∧
      ∀ᶠ z in 𝓝[≠] (0:ℂ), immersionGaussLogDerivative (X ∘ A.endChart.coord.symm) z-
        I*(D.pitch:ℂ)*immersionComplexCoefficient (X ∘ A.endChart.coord.symm) z 2=Q z := by
  let E := A.endChart
  let Y := X ∘ E.coord.symm
  have reg := harmonic_immersion_chart_maximal charts A.holomorphic
  have order : meromorphicOrderAt (fun w => immersionComplexCoefficient Y w 2) 0≠⊤ := by rw [A.heightOrder]; decide
  have nz := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero A.height).mp order
  have good : ∀ᶠ z in 𝓝[≠] (0:ℂ), z∈E.coord.target ∧ ContDiffAt ℝ 2 Y z ∧
      Function.Injective (fderiv ℝ Y z) ∧ ComplexNull (immersionComplexCoefficient Y z) ∧ immersionComplexCoefficient Y z 2≠0 := by
    filter_upwards [nz,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) E.radius_pos)] with z hn ne small
    have ht := E.mem_target_of_ball_ne small ne
    have h := reg z ht
    have analytic : AnalyticAt ℝ Y z := analyticAt_pi_iff.mpr (fun j => _root_.HarmonicAt.analyticAt (h.1 j))
    exact ⟨ht,analytic.contDiffAt,h.2.2,immersionComplexCoefficient_null h.2.1,hn⟩
  obtain ⟨R,Rp,inBall⟩ := Metric.mem_nhdsWithin_iff.mp good
  apply geometric_end_from_essential_horizontal_tangent X closed charts A
  intro r rp
  let d := min r R
  let U := {z : ℂ | 0<‖z‖ ∧ ‖z‖<d}
  obtain ⟨B⟩ := cylinders d (lt_min rp Rp)
  have atPoint (z : ℂ) (hz : z∈U) :=
    inBall (show z∈ball (0:ℂ) R ∩ {0}ᶜ from
      ⟨mem_ball_zero_iff.mpr (hz.2.trans_le (min_le_right _ _)),norm_pos_iff.mp hz.1⟩)
  have emb : InjOn Y U := fun u hu v hv eq =>
    E.coord.symm.injOn (atPoint u hu).1 (atPoint v hv).1 (closed.injective eq)
  obtain ⟨p,loop,inside,essential,L,lifted,single⟩ := B.peripheral_log emb (fun z hz => (atPoint z hz).2)
  exact ⟨p,loop,fun s => ⟨(inside s).1,(inside s).2.trans_le (min_le_left _ _)⟩,essential,L,lifted,single⟩

end TwoAxisHelicoid
