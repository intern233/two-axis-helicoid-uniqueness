import TwoAxisHelicoid.PaperStableImmersedFlatGraph
import TwoAxisHelicoid.PaperIntrinsicSeparatorBoundaryDistance
import TwoAxisHelicoid.ConformalDomainRegularLocus
import TwoAxisHelicoid.TubeStableDisk
namespace TwoAxisHelicoid.Paper
open Complex Set Function Bundle Manifold Filter Metric Topology MeasureTheory InnerProductSpace
open scoped ContDiff Manifold Topology RealInnerProductSpace TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Metric DifferentialGeometry.Topology
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
noncomputable section
local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- A genuine unbranched Morrey separator with far-away boundary and an actual
near-center intersection yields a flat embedded graph patch there. All
intrinsic metric, stability, radius-compactness, and exponential-chart
hypotheses are supplied by the construction of the same disk. -/
theorem morrey_separator_produces_physical_graph
    {U : TopologicalSpace.Opens E3} {δ : E3 → ℝ}
    (hδ : ContMDiff 𝓘(ℝ,E3) 𝓘(ℝ,ℝ) ∞ δ) (hU : ∀ x,x∈U ↔ 0<δ x)
    (flat : ∃ C ρ : ℝ,0<ρ ∧ ∀ x : E3,δ x=1 → ∀ w : E3,‖w‖≤ρ → 1-C*‖w‖^4≤δ (x+w))
    {γ : freeLoop U} {q : C(closedDisk,U)}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric (euclideanMetric (E := E3)) hδ U hU) γ q)
    {Q : ℂ → U} (hQ : SmoothDiskExtension (E := E3) q Q)
    (core : ∀ z∈closedBall (0:ℂ) 1,δ (Q z)=1)
    (harmonic : ∀ z∈ball (0:ℂ) 1,HarmonicAt (fun w => (Q w : E3)) z)
    (whole : (barrierRegularLocus Q : Set ℂ)=ball (0:ℂ) 1)
    {c : E3} {a b L R r : ℝ} (Lp : 0<L) (rp : 0<r) (room : 4*r<R)
    (roof : a+2*L≤b) (fit : 3*R≤2*L) (inR : R≤L) (tilt : (2*universalStableCurvatureConstant/L)*R≤1/2)
    (bd : ∀ θ,b<dist (γ θ : E3) c)
    (hit : ∃ z : closedDisk, (q z : E3)∈ball c a) :
    ∃ (z₀ : ℂ) (V : E3) (G : normalReferencePlane V → E3),
      z₀∈ball (0:ℂ) 1 ∧ G 0=(Q z₀ : E3) ∧ G 0∈ball c a ∧ ‖V‖=1 ∧
      ∀ u∈ball (0:normalReferencePlane V) r,
        (∃ z∈ball (0:ℂ) 1,G u=(Q z : E3)) ∧
        (normalReferencePlane V).orthogonalProjectionOnto (G u-G 0)=u ∧
        ContDiffAt ℝ ∞ G u ∧ |⟪V,G u-G 0⟫|≤(2*universalStableCurvatureConstant/L)*R^2 := by
  let N := barrierRegularLocus Q
  let : LocallyCompactSpace N := N.isOpen.locallyCompactSpace
  let : SigmaCompactSpace N := by infer_instance
  let : PreconnectedSpace N := isPreconnected_iff_preconnectedSpace.mp (whole ▸ (convex_ball (0:ℂ) 1).isPreconnected)
  have inside := barrierRegularLocus_inside Q
  have regular := barrierRegularLocus_regular Q
  let g := canonicalDomainRegularMetric hQ N inside regular
  let Y : N → Fin 3 → ℝ := fun x => surfaceCartesianEquiv (Q x : EuclideanSpace ℝ (Fin 3))
  have smoothU : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) ∞
      (fun x : N => (Q x : EuclideanSpace ℝ (Fin 3))) :=
    euclidean_chart_restriction_smooth N _ (canonical_domain_extension_smoothOn hQ N inside)
  have smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y :=
    surfaceCartesianEquiv.contDiff.contMDiff.comp smoothU
  have actual : coordinateToEuclidean ∘ Y=(fun x : N => (Q x : EuclideanSpace ℝ (Fin 3))) := by
    funext x
    exact surfaceEuclidean_toCartesian _
  have isometric (x : N) (v w : TangentSpace 𝓘(ℝ,ℂ) x) :
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) x v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) x w)=
        g.inner x v w := by
    rw [actual]
    rfl
  have harmonicX (z : ℂ) (hz : z∈N) :
      HarmonicAt (surfaceCartesianEquiv ∘ fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z :=
    (harmonic z (inside hz)).comp_CLM surfaceCartesianEquiv.toContinuousLinearMap
  have coordinate (z : ℂ) (hz : z∈N) :=
    euclidean_coordinate_data_of_harmonic_conformal (harmonic z (inside hz))
      (canonical_domain_morrey_bridge hδ U hU hq hQ (inside hz)).2.1
  have smoothX (z : ℂ) (hz : z∈N) :
      ContDiffAt ℝ ∞ (surfaceCartesianEquiv ∘ fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z :=
    (analyticAt_pi_iff.mpr (fun j => _root_.HarmonicAt.analyticAt
      ((coordinate z hz).1 j))).contDiffAt
  have reg := open_surface_regular_atlas N smoothX regular
  have mean (z : ℂ) (hz : z∈N) :
      coordinateMeanCurvature (surfaceCartesianEquiv ∘ fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z=
        0 := by
    have differentiable := (smoothX z hz).differentiableAt (by simp)
    obtain ⟨equal,orthogonal⟩ :=
      (conformalCoordinateDerivatives_iff_dot differentiable).mp (coordinate z hz).2
    exact conformal_harmonic_coordinate_mean_curvature_zero (harmonicX z hz) rfl equal.symm
      orthogonal
  have minimal := open_surface_minimal_atlas N mean
  have intrinsic := canonical_domain_regular_intrinsic_stability hδ U hU flat hq hQ core harmonic
    N inside regular
  let Qc : C(closedBall (0:ℂ) 1,E3) := ⟨fun z => (q z : E3),continuous_subtype_val.comp q.continuous⟩
  have boundary (w : closedBall (0:ℂ) 1) (hw : (w:ℂ)∈sphere 0 1) : b<dist (Qc w) c := by
    obtain ⟨θ,hθ⟩ := morrey_extension_boundary_mem_range hq hQ hw
    change b<dist (q w : E3) c
    rw [←hQ.1 w,←hθ]
    exact bd θ
  obtain ⟨z,hz⟩ := hit
  have interior : (z:ℂ)∈ball 0 1 := by
    by_contra h
    have oncircle : (z:ℂ)∈sphere 0 1 := le_antisymm z.2 (not_lt.mp h)
    have e := boundary z oncircle
    change b<dist (q z : E3) c at e
    linarith [mem_ball.mp hz]
  let p : N := ⟨z,by change (z:ℂ)∈(barrierRegularLocus Q:Set ℂ); rw [whole]; exact interior⟩
  let X : N → E3 := fun w => (Q w : E3)
  have compat (w : N) (hw : (w:ℂ)∈closedBall 0 1) : X w=Qc ⟨w,hw⟩ := congrArg Subtype.val (hQ.1 ⟨w,hw⟩)
  have sp : X p∈ball c a := by rw [compat p z.2]; exact hz
  have short : ∀ x y : N,edist (X x) (X y)≤riemannianEDistOf g x y :=
    isometric_immersion_edist_le_pullback g smoothU (fun x v => by rfl)
  have compact := compact_intrinsic_subdisk_of_boundary_distance N whole Qc g X compat short p
    (by positivity : 0≤2*L) (show dist (X p) c+2*L≤b from by linarith [mem_ball.mp sp]) boundary
  obtain ⟨V,f,unit,zero,graph⟩ := stable_immersed_constructs_flat_graph g smooth isometric reg minimal
    intrinsic.2.1 intrinsic.2.2 p Lp rp room fit inR tilt compact
  refine ⟨z,V,X ∘ f,interior,?_,?_,unit,?_⟩
  · rw [comp_apply,zero]
  · rw [comp_apply,zero]; exact sp
  · intro u hu
    obtain ⟨right,sm,thin⟩ := graph u hu
    refine ⟨⟨f u,inside (f u).2,rfl⟩,?_,?_,?_⟩
    · simpa only [Function.comp_apply,zero,Y,surfaceEuclidean_toCartesian,X] using right
    · simpa only [Function.comp_def,Y,surfaceEuclidean_toCartesian,X] using sm
    · simpa only [Function.comp_apply,zero,Y,surfaceEuclidean_toCartesian,X] using thin
end
end TwoAxisHelicoid.Paper
