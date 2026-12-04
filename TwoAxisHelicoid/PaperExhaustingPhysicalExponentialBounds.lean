import TwoAxisHelicoid.PaperActualExponentialCoordinateJets
import TwoAxisHelicoid.PaperExhaustingClosedHeightBalls
import TwoAxisHelicoid.PaperExhaustingHeightBallGaussianLower
import TwoAxisHelicoid.PaperSmoothPointedJetLimit

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Manifold Bundle Topology Metric DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open scoped Topology Manifold ContDiff RealInnerProductSpace ENNReal
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
private local instance : LocallyCompactSpace (cm1OpenDisk 1) := (cm1OpenDisk 1).isOpen.locallyCompactSpace
private local instance : SigmaCompactSpace (cm1OpenDisk 1) := by infer_instance
private local instance : PreconnectedSpace (cm1OpenDisk 1) :=
  isPreconnected_iff_preconnectedSpace.mp (convex_ball (0:ℂ) 1).isPreconnected

/-- Uniform spatial derivatives, a positive lower speed and positive height
on every prescribed normal-coordinate ball of an actual disk exhaustion. -/
theorem exhausting_physical_disks_have_all_exponential_bounds {ι : Type} [Nonempty ι]
    (l : Filter ι) [l.NeBot] {T : E3 →L[ℝ] ℝ} (unit : ‖T‖≤1) (Y : ι→PhysicalClosedHeightDisk T)
    (esc : ∀ F : Set E3, IsCompact F → F⊆{v : E3 | 0<T v} → ∀ᶠ j in l,
      ∀ w : closedBall (0:ℂ) 1,(w:ℂ)∈sphere 0 1 → (Y j).extension w∉F)
    (p : ι→cm1OpenDisk 1) {C : Set E3} (kc : IsCompact C) (ci : C⊆{v : E3 | 0<T v})
    (anchor : ∀ j, (Y j).X (p j)∈C) {R : ℝ} (rp : 0<R) :
    let Z := fun j => (Y j).toPhysicalStableHeightDisk.inExponentialCoordinates (p j)
    (∃ d, 0<d ∧ ∀ᶠ j in l, ∀ z∈ball (0:ℂ) R, ContDiffAt ℝ ∞ (Z j) z ∧ d≤T (Z j z) ∧
      ∀ v, d*‖v‖ ≤ ‖fderiv ℝ (Z j) z v‖) ∧
    ∀ n : ℕ, ∃ M : ℝ, ∀ᶠ j in l, ∀ z∈ball (0:ℂ) R, ‖iteratedFDeriv ℝ n (Z j) z‖≤M := by
  let Z := fun j => (Y j).toPhysicalStableHeightDisk.inExponentialCoordinates (p j)
  have ne : C.Nonempty := ⟨_,anchor (Classical.choice inferInstance)⟩
  have cb := exhausting_closed_disks_have_compact_height_balls l unit Y esc p kc ne ci anchor (show 0≤3*R by positivity)
  obtain ⟨κ,kp,curv⟩ := exhausting_closed_disks_have_uniform_height_ball_gaussian_lower_bound l unit Y esc p kc ne ci anchor rp.le
  obtain ⟨d,D,dp,Dp,first⟩ := pointed_exponential_disk_uniform_bounds unit (fun j => (Y j).toPhysicalStableHeightDisk) p
    kc ci (.of_forall anchor) rp kp (cb.and curv)
  refine ⟨⟨d,dp,first.mono (fun j h z hz => ⟨(h z hz).2.2.1,(h z hz).1,(h z hz).2.2.2.2⟩)⟩,?_⟩
  obtain ⟨a,c,B,_,ap,cp,_,_,_,charts⟩ := exhausting_disks_have_bounded_geometry_height_charts l unit Y esc p kc ne ci anchor rp.le
  obtain ⟨S,hS,late⟩ := (cb.and (first.and charts)).exists_mem
  let A := S × (ball (0:ℂ) R)
  let j := fun i : A => (i.1:ι)
  let x := fun i : A => (i.2:ℂ)
  have jets := actual_exponential_coordinates_have_uniform_pointed_jets (a:=a) (c:=c) (B:=B) (D:=D)
    unit (fun i : A => (Y (j i)).toPhysicalStableHeightDisk) (fun i => p (j i)) x rp (fun i => i.2.2) ap cp Dp
    (fun i w hw => framed_exp_domain_of_compact_distance_ball _ _ (late _ i.1.2).1
      (ball_subset_ball (by linarith : R≤3*R) hw))
    (fun i w hw => by
      have h := (late _ i.1.2).2.1 w hw
      exact ⟨h.2.1,h.2.2.1,h.2.2.2.1⟩)
    (fun i q hq => by
      obtain ⟨F,P,zero,sw,lo,up,loc⟩ := (late _ i.1.2).2.2 q hq
      exact ⟨F,P,zero,congrFun sw,lo,up,fun w hw => (loc w hw).1⟩)
  intro n
  obtain ⟨M,b⟩ := jets.bounded n
  exact ⟨M,eventually_of_mem hS (fun k hk z hz => b (⟨k,hk⟩,⟨z,hz⟩))⟩

#print axioms exhausting_physical_disks_have_all_exponential_bounds
end TwoAxisHelicoid.Paper

