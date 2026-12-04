import TwoAxisHelicoid.PaperUniformPhysicalGaussFields
import TwoAxisHelicoid.PaperRadialPhysicalPhase
import TwoAxisHelicoid.PaperPointedPhysicalDiskCompactness

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Manifold Bundle Topology Metric DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open scoped Topology Manifold ContDiff RealInnerProductSpace unitInterval ENNReal
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
private local instance : LocallyCompactSpace (cm1OpenDisk 1) := (cm1OpenDisk 1).isOpen.locallyCompactSpace
private local instance : SigmaCompactSpace (cm1OpenDisk 1) := by infer_instance
private local instance : PreconnectedSpace (cm1OpenDisk 1) :=
  isPreconnected_iff_preconnectedSpace.mp (convex_ball (0:ℂ) 1).isPreconnected

/-- In the same exponential coordinates on each physical disk, uniform actual
Gauss charts at points of a bounded height ball control all spatial jets. -/
theorem actual_exponential_coordinates_have_uniform_pointed_jets {ι : Type}
    {T : E3→L[ℝ] ℝ} (unit : ‖T‖≤1) (Y : ι→PhysicalStableHeightDisk T)
    (p : ι→cm1OpenDisk 1) (x : ι→ℂ) {R a c B D : ℝ}
    (rp : 0<R) (inside : ∀ i,x i∈ball 0 R) (ap : 0<a) (cp : 0<c) (dp : 0≤D)
    (dom : ∀ i z, z∈ball (0:ℂ) R → normalFrame (Y i).heightMetric (p i) z ∈ expDomain (Y i).heightMetric (p i))
    (basic : ∀ i z, z∈ball (0:ℂ) R →
      let Z := (Y i).inExponentialCoordinates (p i)
      ‖Z z‖≤D ∧ ContDiffAt ℝ ∞ Z z ∧ ‖fderiv ℝ Z z‖≤D)
    (charts : ∀ i q, riemannianEDistOf (Y i).heightMetric (p i) q≤ENNReal.ofReal R →
      ∃ (F : ℂ→cm1OpenDisk 1) (P : PhysicalGaussPatch a), F 0=q ∧
        (∀ z, P.W z=(Y i).X (F z)) ∧ c≤T (P.W 0) ∧ ‖P.W 0‖≤B ∧
        ∀ z∈ball (0:ℂ) (1/4096),IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F z) :
    UniformSmoothJetsAt (fun i => (Y i).inExponentialCoordinates (p i)) x := by
  let Z := fun i => (Y i).inExponentialCoordinates (p i)
  let E := fun i => framedExpMap (Y i).heightMetric (p i)
  let u := fun q : ℝ × ℂ => q.1 • q.2
  let e := fun i (q : ℝ × ℂ) => (E i (u q) : ℂ)
  let q := fun b : ι × I => ((b.2:ℝ),x b.1)
  let Q := fun b : ι × I => radialPhysicalPhase (Z b.1) (q b)
  have ub (b : ι × I) : u (q b)∈ball 0 R := by
    apply mem_ball_zero_iff.mpr
    change ‖(b.2:ℝ) • x b.1‖<R
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg b.2.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) b.2.2.2).trans_lt (mem_ball_zero_iff.mp (inside b.1))
  have near (b : ι × I) : ∀ᶠ y in 𝓝 (q b), u y∈ball 0 R :=
    (continuous_fst.smul continuous_snd).continuousAt.tendsto.eventually (isOpen_ball.mem_nhds (ub b))
  have es (i : ι) {z : ℂ} (hz : z∈ball 0 R) : ContDiffAt ℝ ∞ (fun w => (E i w : ℂ)) z :=
    (contMDiff_subtype_val.contMDiffAt.comp z (contMDiffAt_framedExpMap _ _ (dom i z hz))).contDiffAt
  have data (b : ι × I) := charts b.1 (E b.1 (u (q b))) ((finite_exponential_distance_le_norm _ _ (dom b.1) (ub b)).trans
    (ENNReal.ofReal_le_ofReal (mem_ball_zero_iff.mp (ub b)).le))
  choose F P zeros physical lower upper loc using data
  have vb (b : ι × I) : ‖(Q b).2‖≤D*R := by
    exact ((fderiv ℝ (Z b.1) (u (q b))).le_opNorm _).trans (mul_le_mul (basic _ _ (ub b)).2.2
      (mem_ball_zero_iff.mp (inside b.1)).le (norm_nonneg _) dp)
  obtain ⟨V,jv,acts⟩ := actual_gauss_patch_fields_have_uniform_jets unit ap cp (fun b : ι × I => Y b.1)
    F P physical lower upper loc (fun b => (Q b).2) ⟨D*R,vb⟩
  have center (b : ι × I) : (P b).W 0=(Q b).1 := by rw [physical,zeros];rfl
  apply radialPhysicalPhase_endpoint_jets Z x
  constructor
  · intro i t
    exact (near (i,t)).mono (fun y h => radialPhysicalPhase_smooth (basic i _ h).2.1)
  · exact ⟨max D (D*R),fun i t => max_le_max (basic i _ (ub (i,t))).1 (vb (i,t))⟩
  · exact radialPhysicalPhase_initial_jets Z x ⟨R,fun i => (mem_ball_zero_iff.mp (inside i)).le⟩
      ⟨D,fun i => (basic i 0 (mem_ball_self rp)).1⟩ ⟨D,fun i => (basic i 0 (mem_ball_self rp)).2.2⟩
  · refine ⟨V,?_,?_⟩
    · have hq : (fun b => ((P b).W 0,(Q b).2)) = Q := funext (fun b => Prod.ext (center b) rfl)
      change UniformSmoothJetsAt V Q
      rw [← hq]
      exact jv
    · intro b
      have act := acts b
      rw [zeros b] at act
      have ce : ContinuousAt (e b.1) (q b) :=
        (es b.1 (ub b)).continuousAt.comp ((continuous_fst.smul continuous_snd).continuousAt (x:=q b))
      filter_upwards [ce.tendsto.eventually act,near b] with y field hy
      let γ := fun t : ℝ => E b.1 (t • y.2)
      have sb : ContDiffAt ℝ ∞ (fun t : ℝ => (γ t : ℂ)) y.1 :=
        (es b.1 hy).comp (f:=fun t : ℝ => t • y.2) y.1 (contDiffAt_id.smul contDiffAt_const)
      have geo : HasGeodesicEquationAt (Y b.1).heightMetric γ y.1 := by
        have h := dom b.1 _ hy
        change normalFrame _ _ (y.1 • y.2)∈_ at h
        rw [map_smul] at h
        simpa only [γ,E,framedExpMap_apply,map_smul] using hasGeodesicEquationAt_expMap_smul _ _ _ h
      exact radialPhysicalPhase_ode (basic _ _ hy).2.1 (field γ y.1 rfl sb geo)

#print axioms actual_exponential_coordinates_have_uniform_pointed_jets
end TwoAxisHelicoid.Paper

