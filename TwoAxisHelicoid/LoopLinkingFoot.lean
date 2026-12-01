import TwoAxisHelicoid.LoopLinkingPushOff
import TwoAxisHelicoid.LoopLinkingCrossing

/-!
The CM configuration with checkable data only: a segment leaving the F6
base disk.

This is the form in which CM I Prop. I.0.16 step 2 ("`∂Γ₁` is linked in `Ω₁`
with `γ_{y₁,y₃}`") and CM IV Lemma II.1.1 ("`∂Σ_b` and `η_y` are linked in
`Ω`") use linking: `κ` is a component of a straight segment minus `Σ`, it
starts at a point `φ z₀` of the disk `Σ'₁` resp. `Σ_b` (parametrized by the F6
disk `φ`) and ends on another part of `Σ`, and the Plateau disk spans the
boundary of that disk. Here:

* the segment `[φ z₀, φ z₀ + e]` leaves the interior point `φ z₀` on the side
  of the F6 normal, transversally (`0 < ⟪n z₀, e⟫`), and meets `φ(D̄)` only at
  its foot;
* its far end is joined back to `φ z₀` by a curve on `Σ`.

Then for every small `ℓ` the F6 Morrey disk meets the segment
(`loop_linking_pushoff_disk_meets_foot_segment`). The crossing data required
by `loop_linking_pushoff_disk_meets_segment` (one transverse crossing with the
push-off disk) is produced by `loop_linking_pushoff_single_crossing`; the
tangency of the F6 normal it needs is `loop_linking_pushoff_tangent` (ball
condition of `tube_pushoff_compact` + `loop_linking_tangent_of_ball`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Manifold Bundle MeasureTheory Topology InnerProductSpace Metric
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}

/-- For an F6 disk on `Σ` the unit normal is orthogonal to the derivative of
the disk at every interior point. -/
theorem loop_linking_pushoff_tangent (embedded : IsClosedEmbedding Y)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    {φ n : ℂ → 𝔼} (smoothφ : ContDiff ℝ ∞ φ)
    (surface : ∀ z∈closedBall (0:ℂ) 1,∃ m : M,φ z=coordinateToEuclidean (Y m) ∧
      TubeUnitNormalAt Y m (n z)) :
    ∀ z∈ball (0:ℂ) 1,∀ v,⟪n z,fderiv ℝ φ z v⟫=0 := by
  have Xclosed : IsClosedEmbedding (coordinateToEuclidean ∘ Y) :=
    ⟨tube_surface_isEmbedding embedded,tube_surface_isClosed embedded⟩
  have Ccompact : IsCompact (φ '' closedBall (0:ℂ) 1) :=
    (isCompact_closedBall (0:ℂ) 1).image smoothφ.continuous
  obtain ⟨r,rpos,push⟩ := tube_pushoff_compact embedded regular
    (Xclosed.isCompact_preimage Ccompact)
  intro z hz v
  obtain ⟨m,hm,hn⟩ := surface z (ball_subset_closedBall hz)
  have mK : m∈(coordinateToEuclidean ∘ Y) ⁻¹' (φ '' closedBall (0:ℂ) 1) :=
    ⟨z,ball_subset_closedBall hz,hm⟩
  have hr2 : |r/2|< r := by rw [abs_of_pos (half_pos rpos)]; exact half_lt_self rpos
  have hinf := (push m mK (n z) hn (r/2) hr2).1
  refine loop_linking_tangent_of_ball (K := range (coordinateToEuclidean ∘ Y))
    (smoothφ.differentiable (by simp) z) ?_ hn.1 rpos ?_ v
  · filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    obtain ⟨m',hm',_⟩ := surface w (ball_subset_closedBall hw)
    exact ⟨m',hm'.symm⟩
  · intro y hy
    have := Metric.infDist_le_dist_of_mem (x := coordinateToEuclidean (Y m)+(r/2)•n z) hy
    rw [hinf,abs_of_pos (half_pos rpos)] at this
    rw [hm]
    exact this

/-- **CM configuration (segment leaving the base disk).** For small `ℓ` the
F6 Morrey disk spanning the push-off loop of `φ` meets every segment that
leaves an interior point `φ z₀` of the disk transversally on the side of the
normal, meets `φ(D̄)` only at its foot, and whose far end is joined back to
`φ z₀` by a curve on `Σ`. -/
theorem loop_linking_pushoff_disk_meets_foot_segment (embedded : IsClosedEmbedding Y)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {x₀ : 𝔼} {R : ℝ} (hR : 0< R)
    (transverse : ∀ q : M,dist (coordinateToEuclidean (Y q)) x₀=R → ∃ p : M,
      q∈(chartAt ℂ p).source ∧ ∃ v : ℂ,
        ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ p).symm) (chartAt ℂ p q) v),
          x₀-coordinateToEuclidean (Y q)⟫≠0)
    {Ω : Set 𝔼} (hΩ : IsOpen Ω) (hsub : Ω⊆ball x₀ R \ range (coordinateToEuclidean ∘ Y))
    (clopen : IsOpen ((ball x₀ R \ range (coordinateToEuclidean ∘ Y)) \ Ω))
    {φ n : ℂ → 𝔼} (smoothφ : ContDiff ℝ ∞ φ) (smoothn : ContDiff ℝ ∞ n)
    (surface : ∀ z∈closedBall (0:ℂ) 1,∃ m : M,φ z=coordinateToEuclidean (Y m) ∧
      TubeUnitNormalAt Y m (n z))
    (inside : ∀ z∈closedBall (0:ℂ) 1,φ z∈ball x₀ R)
    (injective : InjOn φ (sphere (0:ℂ) 1))
    (immersed : ∀ w∈sphere (0:ℂ) 1,fderiv ℝ φ w (w*I)≠0)
    (side : ∀ᶠ s in 𝓝[>] (0:ℝ),φ 0+s•n 0∈Ω)
    {z₀ : ℂ} (hz₀ : z₀∈ball (0:ℂ) 1) (immersed₀ : Injective (fderiv ℝ φ z₀)) {e : 𝔼}
    (outward : 0<⟪n z₀,e⟫)
    (only : ∀ z∈closedBall (0:ℂ) 1,∀ t∈Icc (0:ℝ) 1,φ z=φ z₀+t•e → z=z₀ ∧ t=0)
    (μ : Path (φ z₀+e) (φ z₀)) (onSurface : ∀ t,μ t∈range (coordinateToEuclidean ∘ Y)) :
    ∃ ℓ₀>0,∀ ℓ,0< ℓ → ℓ< ℓ₀ →
      ∃ h : IsTubeRegionBarrier (range (coordinateToEuclidean ∘ Y)) Ω x₀ R (2*ℓ)
          (tubeBarrier Ω (range (coordinateToEuclidean ∘ Y)) x₀ R ℓ),
        ∃ γU : freeLoop h.positive,IsSmoothEmbeddedLoop (E := 𝔼) γU ∧
          (∀ t : ℝ,(γU (t:loopCircle) : 𝔼)=φ (circleMap 0 1 (2*Real.pi*t))+
            (3*ℓ)•n (circleMap 0 1 (2*Real.pi*t))) ∧
          ∃ q : C(closedDisk,h.positive),
            IsMorreyDisk (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) h.smooth
              h.positive h.mem_positive) γU q ∧
            (∀ z,(q z : 𝔼)∈Ω) ∧ ∃ z : closedDisk,(q z : 𝔼)∈segment ℝ (φ z₀) (φ z₀+e) := by
  obtain ⟨ℓ₂,hℓ₂,F6⟩ := loop_linking_pushoff_disk_meets_segment embedded regular minimal hR
    transverse hΩ hsub clopen smoothφ smoothn surface inside injective immersed side
  have tangent := loop_linking_pushoff_tangent embedded regular smoothφ surface
  have unitNear : ∀ᶠ z in 𝓝 z₀,‖n z‖=1 := by
    filter_upwards [isOpen_ball.mem_nhds hz₀] with z hz
    obtain ⟨m,_,hn⟩ := surface z (ball_subset_closedBall hz)
    exact hn.1
  have tangentNear : ∀ᶠ z in 𝓝 z₀,∀ v,⟪n z,fderiv ℝ φ z v⟫=0 := by
    filter_upwards [isOpen_ball.mem_nhds hz₀] with z hz
    exact tangent z hz
  have two : (2:WithTop ℕ∞)≤∞ := by simp
  obtain ⟨ℓ₁,hℓ₁,cross⟩ := loop_linking_pushoff_single_crossing (smoothφ.of_le two)
    (smoothn.of_le two) hz₀ unitNear tangentNear immersed₀ outward only
  refine ⟨min ℓ₁ ℓ₂,lt_min hℓ₁ hℓ₂,fun ℓ hℓ hℓ' => ?_⟩
  obtain ⟨h,γU,hγ,formula,q,morrey,qΩ,_,meets⟩ := F6 ℓ hℓ (hℓ'.trans_le (min_le_right _ _))
  obtain ⟨z₁,hz₁,iff,transv⟩ := cross ℓ hℓ (hℓ'.trans_le (min_le_left _ _))
  refine ⟨h,γU,hγ,formula,q,morrey,qΩ,?_⟩
  refine meets μ onSurface {z₁} (fun z hz => ?_) (by simp) (fun z hz => ?_) (fun z hz ζ t ht => ?_)
  · rw [Finset.mem_singleton] at hz
    rw [hz]
    exact mem_ball_zero_iff.mp hz₁
  · rw [Finset.mem_singleton]
    exact iff z hz
  · rw [Finset.mem_singleton] at hz
    rw [hz] at ht
    rw [add_sub_cancel_left] at ht
    exact transv ζ t ht

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.loop_linking_pushoff_tangent
#print axioms TwoAxisHelicoid.loop_linking_pushoff_disk_meets_foot_segment
