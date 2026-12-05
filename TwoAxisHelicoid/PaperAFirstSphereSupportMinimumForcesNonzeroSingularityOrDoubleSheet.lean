import TwoAxisHelicoid.PaperRegularSingleSupportHasNoSameSphereMinimaNearANonminimum
import TwoAxisHelicoid.PaperConnectedSublevelForcesAnExceptionalContactAtTheTopSphere
import TwoAxisHelicoid.PaperFirstMergerLimitJoinsOriginWithinExactUnitBall
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric
open scoped Topology

/-- If the actual first merger is a support-radius minimum then its critical-ball
component meets the same sphere at a different nonminimum point which is singular
or a true double sheet. Equal-radius support minima actually accumulate there. -/
theorem FirstMergerRawBlowdown.first_sphere_support_minimum_forces_exceptional_nonminimum
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {N:E3→E3}(normal:IsGeometricUnitNormalField s.image N):
    let K:=connectedComponentIn (closedBall (0:E3) 1∩D.L) 0
    let ρ:=fun x:E3=>‖x‖^2
    IsLocalMinOn ρ D.L D.x→∃y∈K,‖y‖=1 ∧ y≠D.x ∧ ¬IsLocalMinOn ρ D.L y ∧
      y∈closure {z|z∈K ∧ ρ z=1 ∧ IsLocalMinOn ρ D.L z} ∧
      (y∈D.P ∨ HasDoubleNormalSheets s (N ∘ coordinateToEuclidean ∘ s.position) a D.l D.P D.L y):=by
  intro K ρ mx
  have sub:K⊆(closedBall (0:E3) 1∩D.L):=connectedComponentIn_subset _ _
  have ok:(0:E3)∈K:=mem_connectedComponentIn ⟨mem_closedBall_self zero_le_one,D.inside D.origin⟩
  have eq:ρ D.x=1:=by simp [ρ,D.xunit]
  have bound:∀z∈K,ρ z≤1:=by
    intro z zk
    have v:=mem_closedBall_zero_iff.mp (sub zk).1
    change ‖z‖^2≤1
    nlinarith [norm_nonneg z]
  obtain ⟨y,yk,level,no,near⟩:=connected_sublevel_carries_a_boundary_point_of_its_same_level_minima
    (K:=K) (f:=ρ) isPreconnected_connectedComponentIn (fun z zk=>(sub zk).2) (continuous_norm.pow 2)
    bound D.attachment_connected_to_origin_within_critical_ball eq mx ok (by norm_num [ρ])
  have un:‖y‖=1:=by change ‖y‖^2=1 at level;nlinarith [norm_nonneg y]
  refine ⟨y,yk,un,(fun h=>no (h ▸ mx)),no,near,?_⟩
  by_contra! away
  have noNear:=D.single_regular_point_separates_same_radius_support_minima ⟨(sub yk).2,away.1⟩ normal away.2 no
  obtain ⟨z,⟨zk,zu,zm⟩,excludes⟩:=((mem_closure_iff_frequently.mp near).and_eventually noNear).exists
  exact excludes (sub zk).2 (zu.trans level.symm) zm
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.first_sphere_support_minimum_forces_exceptional_nonminimum
