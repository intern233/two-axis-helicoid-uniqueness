import TwoAxisHelicoid.PaperMorreyHeightExponentialDisks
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

/-- A physical Morrey separator retains its continuous map on the *closed*
unit disk, so its true boundary can be used at any center in its image. -/
structure PhysicalClosedHeightDisk (T:E3→L[ℝ]ℝ) extends PhysicalStableHeightDisk T where
  extension:C(closedBall (0:ℂ) 1,E3)
  agree:∀ z:closedBall (0:ℂ) 1,X z=extension z

/-- Extract the actual positive halfspace disk and its physical boundary
together before choosing any intrinsic ball, curvature scale or chart. -/
theorem HasAnchoredMorreySeparator.exists_closed_height_disk
    {Surf C:Set E3} {c:E3} {R B tol:ℝ} (sep:HasAnchoredMorreySeparator Surf c R B tol C)
    (T:E3→L[ℝ]ℝ) (wholeHalf:closedBall c R⊆{y|0<T y}) (cin:C⊆ball c (B-tol)) :
    ∃ (Y:PhysicalClosedHeightDisk T) (p:cm1OpenDisk 1),Y.X p∈C ∧
      (∀ w∈cm1OpenDisk 1,Y.X w∉Surf) ∧
      (∀ z:closedBall (0:ℂ) 1,(z:ℂ)∈sphere 0 1 → B-tol<dist (Y.extension z) c) := by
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
  let Z:PhysicalClosedHeightDisk T:=⟨Y,Qc,fun z=>congrArg Subtype.val (ext.1 z)⟩
  exact ⟨Z,p,pin,fun w hw=>(inside w (ball_subset_closedBall hw)).2,bdout⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.HasAnchoredMorreySeparator.exists_closed_height_disk
