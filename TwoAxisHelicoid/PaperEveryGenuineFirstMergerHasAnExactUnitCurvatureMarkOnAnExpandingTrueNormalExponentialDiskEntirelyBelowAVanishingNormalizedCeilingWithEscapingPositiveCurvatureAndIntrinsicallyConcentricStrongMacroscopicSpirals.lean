import TwoAxisHelicoid.PaperAtTheSameVanishingWeightFirstMergerOriginOneExactUnitCurvatureMarkIsJoinedByVanishingNormalizedOriginalPathLengthToStrongCoresCarryingMacroscopicSpiralsOfEveryTurnCount
import TwoAxisHelicoid.PaperOnEverySecondaryFirstMergerZoomWithAnyGenuineSingularityAVanishingIntrinsicHeightCurvatureProductForcesTheWholeOfEachFiniteOriginalIntrinsicBallIntoTheClosedLowerHalfspace
import TwoAxisHelicoid.PaperFiniteNormalizedOneSidedHeightWindowsAtAnyRemoteMaterialOriginYieldAGrowingTrueNormalExponentialBallWithVanishingNormalizedCeilingAndShrinkingParentScaleRadius
set_option maxHeartbeats 1000000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Manifold Bundle
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- In the curvature normalization at the marked point, the entire true
normal disk has expanding radius and a ceiling going to zero at its center.
The same normalization contains a positive curved sample beyond every fixed
intrinsic window and all-turn spiral cores at vanishing intrinsic distance. -/
theorem every_genuine_first_merger_has_an_exact_unit_curvature_mark_on_an_expanding_normal_exponential_disk_with_vanishing_normalized_ceiling_and_intrinsically_concentric_strong_macroscopic_spirals
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {m:E3}(flat:IsFlatBlowdownPlane D.atlas m 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let κ:=fun i=>surfaceCurvatureScale (fun u=>a i • s.position u)
    ∃n:E3,(n=m ∨ n= -m) ∧ IsFlatBlowdownPlane D.atlas n 0 ∧ ∃w∈D.P,inner ℝ w n=0 ∧ ‖w‖=1 ∧
    ∃(p q:ℕ→s.carrier)(e R:ℕ→ℝ),Tendsto e (D.l:Filter ℕ) (𝓝 0) ∧ Tendsto R (D.l:Filter ℕ) atTop ∧
    let c:=fun i=>κ i (p i)
    let o:=fun i=>X i (p i)
    let Z:=fun i (u:s.carrier)=>c i • (X i u-o i)
    let h:=fun i (u:s.carrier)=>inner ℝ (X i u-o i) n
    let S:=ActualSecondaryCurvatureConcentrations s a (fun i=>(c i)⁻¹) o (D.l:Filter ℕ)
    Tendsto o (D.l:Filter ℕ) (𝓝 w) ∧ Tendsto c (D.l:Filter ℕ) atTop ∧ (0:E3)∈S ∧
    (∀ᶠ i in (D.l:Filter ℕ),∀u:s.carrier,HasShortPhysicalPath (X i) (p i) u (R i)→inner ℝ (X i u) n≤(R i)⁻¹) ∧
    (∀ᶠ i in (D.l:Filter ℕ),∀u:s.carrier,HasShortPhysicalPath (X i) (p i) u (R i/c i)→h i u*κ i u≤e i) ∧
    (∀ᶠ i in (D.l:Filter ℕ),¬HasShortPhysicalPath (X i) (p i) (q i) (R i/c i)) ∧
    (∀M>0,∀ᶠ i in (D.l:Filter ℕ),¬HasShortPhysicalPath (X i) (p i) (q i) (M/c i)) ∧
    (∃y:E3,0< inner ℝ y n ∧ Tendsto (fun i=>Z i (q i)) (D.l:Filter ℕ) (𝓝 y) ∧
      (∃δ>0,∀ᶠ i in (D.l:Filter ℕ),δ≤(c i)⁻¹*κ i (q i)) ∧
      (y∈S ∨ ∃ζ>0,∀z∈S,ζ≤|inner ℝ z n-inner ℝ y n|)) ∧
    (∃G:ℕ→ℝ,(∀i,0<G i) ∧ Tendsto G (D.l:Filter ℕ) atTop ∧ Tendsto (fun i=>G i/c i) (D.l:Filter ℕ) (𝓝 0) ∧
      ∀ᶠ i in (D.l:Filter ℕ),IsNormalIntrinsicBall s.physicalInducedMetric (p i) ((G i/c i)/a i) ∧
      (∀u:s.carrier,HasShortPhysicalPath (X i) (p i) u (G i/c i)→inner ℝ (Z i u) n<(G i)⁻¹) ∧
      ∀u:s.carrier,riemannianEDistOf s.physicalInducedMetric (p i) u<ENNReal.ofReal ((G i/c i)/a i)→inner ℝ (Z i u) n<(G i)⁻¹) ∧
    ∃(r:ℕ→s.carrier)(δ:ℕ→ℝ),Tendsto δ (D.l:Filter ℕ) (𝓝 0) ∧ Tendsto (fun i=>Z i (r i)) (D.l:Filter ℕ) (𝓝 0) ∧
    Tendsto (fun i=>(c i)⁻¹*κ i (r i)) (D.l:Filter ℕ) atTop ∧
    (∀ᶠ i in (D.l:Filter ℕ),HasShortPhysicalPath (X i) (p i) (r i) (δ i/c i)) ∧
    (∀K>0,∀ᶠ i in (D.l:Filter ℕ),∀u:s.carrier,HasShortPhysicalPath (X i) (r i) u (K/κ i (r i))→κ i u≤2*κ i (r i)) ∧
    ∀N:ℕ,24≤N→∀ρ>0,∃σ L C:ℝ,0<σ ∧ σ≤ρ ∧ 0<L ∧ 1≤C ∧ ∀ᶠ i in (D.l:Filter ℕ),Nonempty (OppositelyOrientedOriginalInterleavingSheets s ν (a i) (r i) (C/κ i (r i)) L N σ) := by
  intro X κ
  obtain ⟨n,sg,cn,w,ws,wh,wu,p,q,e,R,ez,rg,pw,pc,hit,roof,law,outside,escape,above,strong⟩:=every_first_merger_has_an_exact_unit_curvature_material_mark_with_vanishing_positive_height_curvature_barrier_and_concentric_strong_spiral_cores_joined_by_vanishing_normalized_true_paths_while_a_separated_positive_curved_mark_escapes D flat normal
  let c:=fun i=>κ i (p i)
  let o:=fun i=>X i (p i)
  let Z:=fun i (u:s.carrier)=>c i • (X i u-o i)
  have nz:w≠0:=norm_ne_zero_iff.mp (by rw [wu];norm_num)
  have cap(M:ℝ)(_mp:0<M):∀ᶠ i in (D.l:Filter ℕ),∀u:s.carrier,HasShortPhysicalPath (X i) (p i) u (M/c i)→inner ℝ (Z i u) n*((c i)⁻¹*κ i u)≤e i:=by
    filter_upwards [law,rg.eventually_ge_atTop M,pc.eventually_gt_atTop 0] with i small space ci u path
    have b:=small u (path.mono (div_le_div_of_nonneg_right space ci.le))
    change (inner ℝ (c i • (X i u-o i)) n)*((c i)⁻¹*κ i u)≤e i
    rw [real_inner_smul_left]
    change inner ℝ (X i u-o i) n*κ i u≤e i at b
    convert b using 1
    show c i*inner ℝ (X i u-o i) n*((c i)⁻¹*κ i u)=inner ℝ (X i u-o i) n*κ i u
    calc
      _=(c i*(c i)⁻¹)*(inner ℝ (X i u-o i) n*κ i u):=by ring
      _= _:=by rw [mul_inv_cancel₀ (show 0<c i from ci).ne',one_mul]
  have every:=on_a_secondary_first_merger_zoom_with_one_genuine_singularity_a_vanishing_height_curvature_product_on_all_finite_true_path_windows_forces_uniform_nonpositive_height_on_every_such_window D nz wh cn normal p pc ez pw ⟨0,hit⟩ cap
  have disks:=uniform_asymptotic_nonpositive_height_on_every_fixed_own_intrinsic_window_at_a_remote_original_mark_gives_one_expanding_true_normal_exponential_disk_with_vanishing_normalized_ceiling s D.l D.finer p nz D.marks.positive (D.marks.shrinks.mono_left D.finer) pc pw every
  exact ⟨n,sg,cn,w,ws,wh,wu,p,q,e,R,ez,rg,pw,pc,hit,roof,law,outside,escape,above,disks,strong⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_genuine_first_merger_has_an_exact_unit_curvature_mark_on_an_expanding_normal_exponential_disk_with_vanishing_normalized_ceiling_and_intrinsically_concentric_strong_macroscopic_spirals
