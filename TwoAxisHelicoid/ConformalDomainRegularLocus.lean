import TwoAxisHelicoid.ConformalDomainHull
import TwoAxisHelicoid.ConformalDomainStableImmersion
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
The full regular locus of a Morrey disk of the conformal domain metric
lying in `{δ = 1}` as a connected stable minimal surface.

The branch set is finite on every compact subset of the open disk, hence
countable, and the open unit disk minus a countable set is connected
(it is homeomorphic to the plane minus a countable set). The universal
intrinsic curvature estimate therefore holds on every compact intrinsic
ball of the regular locus, and if the boundary loop lies in a thin slab,
the disk lies in the same slab and every such ball contains an embedded
graph over the slab plane.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Function Manifold Bundle MeasureTheory Topology InnerProductSpace Metric
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open scoped Topology ContDiff Manifold TwoAxisHelicoid.PlateauOperators RealInnerProductSpace

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

private local instance (N : TopologicalSpace.Opens ℂ) : LocallyCompactSpace N :=
  N.isOpen.locallyCompactSpace
private local instance (N : TopologicalSpace.Opens ℂ) : SigmaCompactSpace N := by infer_instance

/-- The open unit disk minus a countable set is preconnected. -/
theorem unit_ball_diff_countable_isPreconnected {B : Set ℂ} (hB : B.Countable) :
    IsPreconnected (ball (0:ℂ) 1\B) := by
  let φ : ℂ ≃ₜ ball (0:ℂ) 1 := Homeomorph.unitBall
  let f : ℂ → ℂ := fun z => (φ z : ℂ)
  have injective : Function.Injective f := Subtype.val_injective.comp φ.injective
  have countable : (f ⁻¹' B).Countable := hB.preimage injective
  have connected : IsConnected (f ⁻¹' B)ᶜ :=
    countable.isConnected_compl_of_one_lt_rank
      (by simp only [Complex.rank_real_complex,Nat.one_lt_ofNat])
  have image : f '' (f ⁻¹' B)ᶜ=ball (0:ℂ) 1\B := by
    ext w
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨(φ z).property,hz⟩
    · rintro ⟨hw,hwB⟩
      refine ⟨φ.symm ⟨w,hw⟩,?_,?_⟩
      · change f (φ.symm ⟨w,hw⟩)∉B
        simpa [f] using hwB
      · simp [f]
  rw [← image]
  exact connected.isPreconnected.image f (continuous_subtype_val.comp φ.continuous).continuousOn

/-- The regular locus of a disk extension, as an open subset of the
parameter plane. -/
def barrierRegularLocus {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))} (Q : ℂ → U) :
    TopologicalSpace.Opens ℂ :=
  ⟨interior {z∈ball (0:ℂ) 1 | Function.Injective
    (fderiv ℝ (surfaceCartesianEquiv ∘ fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z)},
    isOpen_interior⟩

theorem barrierRegularLocus_inside {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (Q : ℂ → U) : (barrierRegularLocus Q : Set ℂ)⊆ball (0:ℂ) 1 :=
  fun _ hz => (interior_subset hz).1

theorem barrierRegularLocus_regular {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (Q : ℂ → U) : ∀ z∈barrierRegularLocus Q,Function.Injective
      (fderiv ℝ (surfaceCartesianEquiv ∘ fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z) :=
  fun _ hz => (interior_subset hz).2

/-- The actual induced metric on the regular locus. -/
def barrierRegularMetric {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    {q : C(closedDisk,U)} {Q : ℂ → U}
    (hQ : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) q Q) :
    SmoothRiemannianMetric 𝓘(ℝ,ℂ) (barrierRegularLocus Q) :=
  canonicalDomainRegularMetric hQ (barrierRegularLocus Q) (barrierRegularLocus_inside Q)
    (barrierRegularLocus_regular Q)

section Domain

variable {δ : EuclideanSpace ℝ (Fin 3) → ℝ}
  (hδ : ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ,ℝ) ∞ δ)
  (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) (hU : ∀ x,x∈U ↔ 0<δ x)

/-- The regular locus of a Morrey disk of the conformal domain metric with
Euclidean harmonic extension spanning a smooth embedded loop is the set of
regular interior points; it is nonempty and connected. -/
theorem barrier_regular_locus_data {γU : freeLoop U}
    (hγ : IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3)) γU) {q : C(closedDisk,U)}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric
      (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) hδ U hU) γU q)
    {Q : ℂ → U} (hQ : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) q Q)
    (harmonic : ∀ z∈ball (0:ℂ) 1,HarmonicAt (fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z) :
    (barrierRegularLocus Q : Set ℂ)={z∈ball (0:ℂ) 1 | Function.Injective
      (fderiv ℝ (surfaceCartesianEquiv ∘ fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z)} ∧
    PreconnectedSpace (barrierRegularLocus Q) ∧ Nonempty (barrierRegularLocus Q) := by
  let X := surfaceCartesianEquiv ∘ fun w => (Q w : EuclideanSpace ℝ (Fin 3))
  have coordinate (z : ℂ) (hz : z∈ball (0:ℂ) 1) :=
    euclidean_coordinate_data_of_harmonic_conformal (harmonic z hz)
      (canonical_domain_morrey_bridge hδ U hU hq hQ hz).2.1
  have varied := canonical_domain_morrey_coordinates_nonconstant hδ U hU hq hQ
    (smooth_embedded_open_loop_nonconstant hγ)
  have connected : IsConnected (ball (0:ℂ) 1) :=
    ⟨⟨0,mem_ball_self zero_lt_one⟩,(convex_ball (0:ℂ) 1).isPreconnected⟩
  have openNonempty := harmonic_conformal_regular_locus_open_nonempty isOpen_ball
    connected.isPreconnected (fun z hz => (coordinate z hz).1) (fun z hz => (coordinate z hz).2)
    varied
  have finite (K : Set ℂ) (compactK : IsCompact K) (inside : K⊆ball (0:ℂ) 1) :
      {z∈K | ¬Function.Injective (fderiv ℝ X z)}.Finite :=
    harmonic_conformal_finite_branch_points isOpen_ball connected
      (fun z hz => (coordinate z hz).1) (fun z hz => (coordinate z hz).2) varied compactK inside
  have equal : (barrierRegularLocus Q : Set ℂ)=
      {z∈ball (0:ℂ) 1 | Function.Injective (fderiv ℝ X z)} :=
    interior_eq_iff_isOpen.mpr openNonempty.1
  let B := {z∈ball (0:ℂ) 1 | ¬Function.Injective (fderiv ℝ X z)}
  have radius (n : ℕ) : closedBall (0:ℂ) (1-1/((n:ℝ)+1))⊆ball (0:ℂ) 1 := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    rw [mem_ball_zero_iff]
    have positive : 0<1/((n:ℝ)+1) := by positivity
    linarith
  have cover : B⊆⋃ n : ℕ,{z∈closedBall (0:ℂ) (1-1/((n:ℝ)+1)) |
      ¬Function.Injective (fderiv ℝ X z)} := by
    intro z hz
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (mem_ball_zero_iff.mp hz.1))
    refine mem_iUnion.mpr ⟨n,?_,hz.2⟩
    rw [mem_closedBall_zero_iff]
    linarith
  have countable : B.Countable :=
    (countable_iUnion fun n => (finite _ (isCompact_closedBall _ _) (radius n)).countable).mono
      cover
  have difference : {z∈ball (0:ℂ) 1 | Function.Injective (fderiv ℝ X z)}=ball (0:ℂ) 1\B := by
    ext z
    simp only [B,mem_ofPred_eq,mem_sdiff,not_and,not_not]
    tauto
  have preconnected : IsPreconnected (barrierRegularLocus Q : Set ℂ) := by
    rw [equal,difference]
    exact unit_ball_diff_countable_isPreconnected countable
  refine ⟨equal,isPreconnected_iff_preconnectedSpace.mp preconnected,?_⟩
  obtain ⟨z,hz⟩ := openNonempty.2
  have member : z∈(barrierRegularLocus Q : Set ℂ) := by
    rw [equal]
    exact hz
  exact ⟨⟨z,member⟩⟩

/-- The universal intrinsic curvature estimate on every compact intrinsic
ball of the full regular locus of the barrier disk. -/
theorem barrier_regular_locus_curvature_estimate
    (flat : ∃ C ρ : ℝ,0<ρ ∧ ∀ x : EuclideanSpace ℝ (Fin 3),δ x=1 →
      ∀ w : EuclideanSpace ℝ (Fin 3),‖w‖≤ρ → 1-C*‖w‖^4≤δ (x+w))
    {γU : freeLoop U} (hγ : IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3)) γU)
    {q : C(closedDisk,U)}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric
      (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) hδ U hU) γU q)
    {Q : ℂ → U} (hQ : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) q Q)
    (core : ∀ z∈closedBall (0:ℂ) 1,δ (Q z)=1)
    (harmonic : ∀ z∈ball (0:ℂ) 1,HarmonicAt (fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z)
    (p : barrierRegularLocus Q) {R : ℝ} (positive : 0<R)
    (compact : IsCompact {x : barrierRegularLocus Q |
      riemannianEDistOf (barrierRegularMetric hQ) p x≤ENNReal.ofReal (2*R)}) :
    R*surfaceCurvatureScale
      (fun x : barrierRegularLocus Q => surfaceCartesianEquiv (Q x : EuclideanSpace ℝ (Fin 3))) p≤
      universalStableCurvatureConstant := by
  have := (barrier_regular_locus_data hδ U hU hγ hq hQ harmonic).2.1
  exact canonical_domain_regular_intrinsic_curvature_estimate hδ U hU flat hq hQ core harmonic
    (barrierRegularLocus Q) (barrierRegularLocus_inside Q) (barrierRegularLocus_regular Q)
    p positive compact

/-- If the boundary loop lies in a closed slab `{|⟪V, x - c⟫| ≤ h}`, then
every compact intrinsic ball of the regular locus of the barrier disk that
is large compared with `h` contains an embedded graph over the slab plane,
with explicit radius, projection, smoothness and slope bounds. -/
theorem barrier_regular_locus_thin_slab_graph
    (flat : ∃ C ρ : ℝ,0<ρ ∧ ∀ x : EuclideanSpace ℝ (Fin 3),δ x=1 →
      ∀ w : EuclideanSpace ℝ (Fin 3),‖w‖≤ρ → 1-C*‖w‖^4≤δ (x+w))
    {γU : freeLoop U} (hγ : IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3)) γU)
    {q : C(closedDisk,U)}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric
      (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) hδ U hU) γU q)
    {Q : ℂ → U} (hQ : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) q Q)
    (core : ∀ z∈closedBall (0:ℂ) 1,δ (Q z)=1)
    (harmonic : ∀ z∈ball (0:ℂ) 1,HarmonicAt (fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z)
    (p : barrierRegularLocus Q) {R : ℝ} (positive : 0<R)
    (compact : IsCompact {x : barrierRegularLocus Q |
      riemannianEDistOf (barrierRegularMetric hQ) p x≤ENNReal.ofReal (2*R)})
    {V : SurfaceEuclideanSpace} (unit : ‖V‖=1) (c : EuclideanSpace ℝ (Fin 3)) {h : ℝ}
    (positiveH : 0<h)
    (boundary : ∀ θ,|⟪V,(γU θ : EuclideanSpace ℝ (Fin 3))-c⟫|≤h)
    (thin : 2*h≤R/(393216*universalStableCurvatureConstant)) :
    ∃ f : normalReferencePlane V → barrierRegularLocus Q,f 0=p ∧
      ∀ v∈ball (0:normalReferencePlane V) (R/(131072*universalStableCurvatureConstant)),
        riemannianEDistOf (barrierRegularMetric hQ) p (f v)≤ENNReal.ofReal R ∧
        (normalReferencePlane V).orthogonalProjectionOnto
          ((Q (f v) : EuclideanSpace ℝ (Fin 3))-(Q p : EuclideanSpace ℝ (Fin 3)))=v ∧
        ContMDiffAt 𝓘(ℝ,normalReferencePlane V) 𝓘(ℝ,ℂ) ∞ f v ∧
        ContDiffAt ℝ ∞ (fun w => (Q (f w) : EuclideanSpace ℝ (Fin 3))) v ∧
        ∀ w,‖fderiv ℝ (fun z => (Q (f z) : EuclideanSpace ℝ (Fin 3))) v w‖≤2*‖w‖ := by
  have := (barrier_regular_locus_data hδ U hU hγ hq hQ harmonic).2.1
  let N := barrierRegularLocus Q
  let g := barrierRegularMetric hQ
  let Y : N → Fin 3 → ℝ := fun x => surfaceCartesianEquiv (Q x : EuclideanSpace ℝ (Fin 3))
  obtain ⟨smooth,isometric,reg,minimal,nonpositive,stable⟩ :=
    canonical_domain_regular_stable_immersion hδ U hU flat hq hQ core harmonic N
      (barrierRegularLocus_inside Q) (barrierRegularLocus_regular Q)
  have smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y := smooth
  have isometricY (x : N) (a b : TangentSpace 𝓘(ℝ,ℂ) x) :
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) x a)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) x b)=
        g.inner x a b := isometric x a b
  have regY : ∀ x,RegularImmersionChart Y (chartAt ℂ x) := reg
  have minimalY : ∀ x,coordinateMeanCurvature (Y ∘ (chartAt ℂ x).symm) ((chartAt ℂ x) x)=0 :=
    minimal
  have actual : coordinateToEuclidean ∘ Y=(fun x : N => (Q x : EuclideanSpace ℝ (Fin 3))) := by
    funext x
    exact surfaceEuclidean_toCartesian _
  have hull := canonical_domain_morrey_slab hδ U hU hq hQ harmonic V c boundary
  have slab : ∀ x : N,riemannianEDistOf g p x≤ENNReal.ofReal R →
      |inner ℝ V (coordinateToEuclidean (Y x-Y p))|≤2*h := by
    intro x _
    have equality : coordinateToEuclidean (Y x-Y p)=
        ((Q x : EuclideanSpace ℝ (Fin 3))-c)-((Q p : EuclideanSpace ℝ (Fin 3))-c) := by
      change coordinateToEuclidean (surfaceCartesianEquiv (Q x : EuclideanSpace ℝ (Fin 3))-
        surfaceCartesianEquiv (Q p : EuclideanSpace ℝ (Fin 3)))=_
      rw [map_sub,surfaceEuclidean_toCartesian,surfaceEuclidean_toCartesian]
      abel
    rw [equality,inner_sub_right]
    have hx := abs_le.mp (hull x (ball_subset_closedBall (barrierRegularLocus_inside Q x.property)))
    have hp := abs_le.mp (hull p (ball_subset_closedBall (barrierRegularLocus_inside Q p.property)))
    exact abs_le.mpr ⟨by linarith [hx.1,hp.2],by linarith [hx.2,hp.1]⟩
  obtain ⟨f,center,graph⟩ := stable_immersed_thin_slab_graph g smoothY isometricY regY minimalY
    nonpositive stable p positive compact unit (by linarith) slab thin
  refine ⟨f,center,?_⟩
  intro v hv
  obtain ⟨distance,right,smoothSection,smoothGraph,bound⟩ := graph v hv
  rw [actual] at smoothGraph bound
  refine ⟨distance,?_,smoothSection,?_,?_⟩
  · simpa only [Y,surfaceEuclidean_toCartesian,map_sub] using right
  · exact smoothGraph
  · exact bound

/-- If the boundary loop lies in a closed slab `{|⟪V, x - c⟫| ≤ h}`, the
small Euclidean ball component of every compact regular intrinsic ball is
trapped in an embedded graph over the slab plane. -/
theorem barrier_regular_locus_thin_component_graph
    (flat : ∃ C ρ : ℝ,0<ρ ∧ ∀ x : EuclideanSpace ℝ (Fin 3),δ x=1 →
      ∀ w : EuclideanSpace ℝ (Fin 3),‖w‖≤ρ → 1-C*‖w‖^4≤δ (x+w))
    {γU : freeLoop U} (hγ : IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3)) γU)
    {q : C(closedDisk,U)}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric
      (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) hδ U hU) γU q)
    {Q : ℂ → U} (hQ : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) q Q)
    (core : ∀ z∈closedBall (0:ℂ) 1,δ (Q z)=1)
    (harmonic : ∀ z∈ball (0:ℂ) 1,HarmonicAt (fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z)
    (p : barrierRegularLocus Q) {R : ℝ} (positive : 0<R)
    (compact : IsCompact {x : barrierRegularLocus Q |
      riemannianEDistOf (barrierRegularMetric hQ) p x≤ENNReal.ofReal (2*R)})
    {V : SurfaceEuclideanSpace} (unit : ‖V‖=1) (c : EuclideanSpace ℝ (Fin 3)) {h : ℝ}
    (positiveH : 0<h)
    (boundary : ∀ θ,|⟪V,(γU θ : EuclideanSpace ℝ (Fin 3))-c⟫|≤h)
    (thin : 2*h≤R/(393216*universalStableCurvatureConstant)) :
    ∃ f : normalReferencePlane V → barrierRegularLocus Q,f 0=p ∧
      IsEmbedding (fun v : ball (0:normalReferencePlane V)
          (R/(131072*universalStableCurvatureConstant)) =>
        (Q (f v) : EuclideanSpace ℝ (Fin 3))) ∧
      connectedComponentIn {x : barrierRegularLocus Q | dist (Q x : EuclideanSpace ℝ (Fin 3))
          (Q p : EuclideanSpace ℝ (Fin 3))<R/(524288*universalStableCurvatureConstant)} p ⊆
        f '' ball (0:normalReferencePlane V) (R/(262144*universalStableCurvatureConstant)) := by
  have := (barrier_regular_locus_data hδ U hU hγ hq hQ harmonic).2.1
  have hull := canonical_domain_morrey_slab hδ U hU hq hQ harmonic V c boundary
  apply canonical_domain_regular_thin_component_graph hδ U hU flat hq hQ core harmonic
    (barrierRegularLocus Q) (barrierRegularLocus_inside Q) (barrierRegularLocus_regular Q)
    p positive compact unit (by linarith : (0:ℝ)<2*h) _ thin
  intro x _
  have hx := abs_le.mp (hull x (ball_subset_closedBall (barrierRegularLocus_inside Q x.property)))
  have hp := abs_le.mp (hull p (ball_subset_closedBall (barrierRegularLocus_inside Q p.property)))
  have equality : (Q x : EuclideanSpace ℝ (Fin 3))-(Q p : EuclideanSpace ℝ (Fin 3))=
      ((Q x : EuclideanSpace ℝ (Fin 3))-c)-((Q p : EuclideanSpace ℝ (Fin 3))-c) := by abel
  rw [equality,inner_sub_right]
  exact abs_le.mpr ⟨by linarith [hx.1,hp.2],by linarith [hx.2,hp.1]⟩

end Domain

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.unit_ball_diff_countable_isPreconnected
#print axioms TwoAxisHelicoid.barrier_regular_locus_data
#print axioms TwoAxisHelicoid.barrier_regular_locus_curvature_estimate
#print axioms TwoAxisHelicoid.barrier_regular_locus_thin_slab_graph
#print axioms TwoAxisHelicoid.barrier_regular_locus_thin_component_graph
