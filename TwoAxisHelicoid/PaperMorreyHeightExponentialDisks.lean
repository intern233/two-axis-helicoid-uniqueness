import TwoAxisHelicoid.PaperScaledAnchoredMorreyDisks
import TwoAxisHelicoid.PaperHarmonicDiskHeightMetric
import TwoAxisHelicoid.PaperCompactSubdiskOfPhysicalTrapping
import TwoAxisHelicoid.PaperHeightBallPhysicalTrapping
import TwoAxisHelicoid.PaperMorreySeparatorPhysicalGraph
import TwoAxisHelicoid.PaperFiniteExponentialPlaneDisk

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Function Filter Metric Manifold Bundle Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

private local instance (N:TopologicalSpace.Opens ℂ) : LocallyCompactSpace N:=N.isOpen.locallyCompactSpace
private local instance (N:TopologicalSpace.Opens ℂ) : SigmaCompactSpace N:=by infer_instance

/-- All metrics and Jacobi integrals refer to the represented disk:
the ordinary metric is the pullback of the Euclidean metric and the
second metric is that same tensor divided by its physical height squared. -/
structure PhysicalStableHeightDisk (T:E3→L[ℝ]ℝ) where
  X:ℂ→E3
  smooth:ContDiffOn ℝ ∞ X (cm1OpenDisk 1)
  harmonic:∀ z∈cm1OpenDisk 1,HarmonicAt X z
  conformal:∀ z∈cm1OpenDisk 1,⟪fderiv ℝ X z 1,fderiv ℝ X z I⟫=0 ∧ ‖fderiv ℝ X z 1‖=‖fderiv ℝ X z I‖
  regular:∀ z∈cm1OpenDisk 1,Injective (fderiv ℝ X z)
  stable:let g:=euclideanChartMetric (cm1OpenDisk 1) X smooth regular
    ∀ φ:cm1OpenDisk 1→ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
      0 ≤ intrinsicJacobiEnergy g (fun p=> -2*surfaceGaussianCurvature g p) φ
  positive:∀ z∈cm1OpenDisk 1,0<T (X z)
  heightMetric:SmoothRiemannianMetric 𝓘(ℝ,ℂ) (cm1OpenDisk 1)
  coefficient:∀ (p:cm1OpenDisk 1) (v w:ℂ),heightMetric.inner p v w=((T (X p))^2)⁻¹*inner ℝ (fderiv ℝ X p v) (fderiv ℝ X p w)
  speed:∀ (p:cm1OpenDisk 1) (v:TangentSpace 𝓘(ℝ,ℂ) p),Real.sqrt (heightMetric.inner p v v)=
        ‖mvfderiv 𝓘(ℝ,ℂ) (fun z:cm1OpenDisk 1=>X z) p v‖/T (X p)
  sectional:∀ (p:cm1OpenDisk 1) (v w:TangentSpace 𝓘(ℝ,ℂ) p),
        heightMetric.inner p (riemannOp (LeviCivita heightMetric) p v w w) v≤0

/-- On all sufficiently large genuine anchored Morrey separators, the
height metric has compact intrinsic balls up to any previously fixed
radius and hence admits a pointed physical exponential disk. -/
theorem anchored_morrey_separator_has_height_exponential_disks
    (T:E3→L[ℝ]ℝ) (unit:‖T‖≤1) {C:Set E3} (compact:IsCompact C) (non:C.Nonempty)
    (inc:C⊆{y:E3|0<T y}) {a:ℝ} (ap:0<a):
    ∃ K:Set E3,IsCompact K ∧ K⊆{y:E3|0<T y} ∧
      ∀ {Surf:Set E3} {c:E3} {R B tol:ℝ}, closedBall c R⊆{y:E3|0<T y} →
        C⊆ball c (B-tol) → K⊆ball c (B-tol) → HasAnchoredMorreySeparator Surf c R B tol C →
        ∃ (Y:PhysicalStableHeightDisk T) (p:cm1OpenDisk 1),
          Y.X p∈C ∧ (∀ z∈cm1OpenDisk 1,Y.X z∉Surf) ∧
          IsCompact {x|riemannianEDistOf Y.heightMetric p x≤ENNReal.ofReal (3*a)} ∧
          ∃ (F:ℂ→cm1OpenDisk 1) (loc:IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F), F 0=p ∧
            ∀ b:ℝ,0≤b → b<a → IsCompact {z|riemannianEDistOf (localPullMetric Y.heightMetric F loc) 0 z≤ENNReal.ofReal b} := by
  obtain ⟨K,kc,ki,trap⟩:=exists_compact_trapping_height_metric_balls T unit compact non inc (3*a)
  refine ⟨K,kc,ki,?_⟩
  intro Surf c R B tol wholeHalf cin kin sep
  obtain ⟨ℓ,_,_,h,γ,_,bd,q,Q,mor,ext,core,harm,inside,unbr,z,hit⟩:=sep
  let D:=cm1OpenDisk 1
  let X:ℂ→E3:=fun w=>(Q w:E3)
  have dn:(D:Set ℂ)⊆ball 0 1:=Subset.rfl
  have reg (w:ℂ) (hw:w∈D) :Injective (fderiv ℝ (surfaceCartesianEquiv ∘ X) w):=
    barrierRegularLocus_regular Q w (by change w∈(barrierRegularLocus Q:Set ℂ);rw [unbr];exact hw)
  have regU (w:ℂ) (hw:w∈D) : Injective (fderiv ℝ X w) :=
    canonical_domain_extension_regular ext hw (reg w hw)
  have sm:ContDiffOn ℝ ∞ X D:=canonical_domain_extension_smoothOn ext D dn
  have conf (w:ℂ) (hw:w∈D):= (canonical_domain_morrey_bridge h.smooth h.positive h.mem_positive mor ext hw).2.1
  have pos (w:ℂ) (hw:w∈D) : 0 < T (X w):=wholeHalf (ball_subset_closedBall (inside w (ball_subset_closedBall hw)).1)
  have jac:=(canonical_domain_regular_intrinsic_stability h.smooth h.positive h.mem_positive h.flat mor ext core harm D dn reg).2.2
  obtain ⟨k,form,speed,sectional⟩:=harmonic_disk_has_nonpositive_height_metric sm harm conf regU T pos
  let Y:PhysicalStableHeightDisk T:=⟨X,sm,harm,conf,regU,jac,pos,k,form,speed,sectional⟩
  let Qc:C(closedBall (0:ℂ) 1,E3):=⟨fun w=>(q w:E3),continuous_subtype_val.comp q.continuous⟩
  have bdout (w:closedBall (0:ℂ) 1) (hw:(w:ℂ)∈sphere 0 1) : B-tol<dist (Qc w) c := by
    obtain ⟨θ,hθ⟩:=morrey_extension_boundary_mem_range mor ext hw
    change B-tol<dist (q w:E3) c
    rw [←ext.1 w,←hθ]
    exact bd θ
  have zi:(z:ℂ)∈D:=by
    by_contra bad
    have out:=bdout z (le_antisymm z.2 (not_lt.mp bad))
    exact (not_lt_of_ge out.le) (cin hit)
  let p:D:=⟨z,zi⟩
  have compat (w:D) (hw:(w:ℂ)∈closedBall 0 1):X w=Qc ⟨w,hw⟩:=congrArg Subtype.val (ext.1 ⟨w,hw⟩)
  have pin:X p∈C:=by rw [compat p z.2];exact hit
  let _ : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.mp (convex_ball (0:ℂ) 1).isPreconnected
  let _ : LocallyCompactSpace D:=D.isOpen.locallyCompactSpace
  let _ : SigmaCompactSpace D:=by infer_instance
  have bounded:=trap k (fun x:D=>X x) ((euclidean_chart_restriction_smooth D X sm).of_le (by simp)) (fun w=>pos _ w.2) speed p pin
  have hcomp:=compact_intrinsic_subdisk_of_physical_trapping D rfl Qc k _ compat p (by positivity : 0≤3*a) kc.isClosed
    (fun x hx=>bounded x hx (by positivity)) (fun w hw hk=>not_lt_of_ge (bdout w hw).le (kin hk))
  refine ⟨Y,p,pin,fun w hw=>(inside w (ball_subset_closedBall hw)).2,hcomp,?_⟩
  exact finite_exp_plane_parameter_with_compact_balls k p ap sectional hcomp

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.anchored_morrey_separator_has_height_exponential_disks
