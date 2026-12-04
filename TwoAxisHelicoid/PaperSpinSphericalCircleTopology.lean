import TwoAxisHelicoid.PaperSpinSphericalCutAssembly
import TwoAxisHelicoid.PaperSpinRoundCircle

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Manifold
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)
namespace SpinHoledSphere
variable {J:Type} (B:SpinHoledSphere J)
theorem circle_parameter_target (j:J):sphere (0:ℂ) (B.cut j)⊆(B.disk j).chart.target:=
  sphere_subset_closedBall.trans ((closedBall_subset_closedBall (B.margin j).le).trans (B.disk j).domain)
theorem circle_compact (j:J):IsCompact (B.circle j):=
  (isCompact_sphere (0:ℂ) (B.cut j)).image_of_continuousOn ((B.disk j).chart.symm.toOpenPartialHomeomorph.continuousOn.mono (B.circle_parameter_target j))
theorem circle_connected (j:J):IsConnected (B.circle j):=by
  have k:IsConnected (sphere (0:ℂ) (B.cut j)):= (spinRoundCircleMap_properties _ (B.positive j)).2.1 ▸ isConnected_range (spinRoundCircleMap _).continuous
  exact k.image _ ((B.disk j).chart.symm.toOpenPartialHomeomorph.continuousOn.mono (B.circle_parameter_target j))
theorem circle_separated (i j:J) (ij:i≠j):Disjoint (B.circle i) (B.circle j):=by
  have sub (k:J):B.circle k⊆(B.disk k).disk (B.disk k).radius:=image_mono (sphere_subset_closedBall.trans (closedBall_subset_closedBall (B.margin k).le))
  exact (B.apart i j ij).mono (sub i) (sub j)
end SpinHoledSphere
variable {J Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [T2Space Y] (B:SpinHoledSphere J) (c:PartialDiffeomorph Rp Rp Y SpinRiemannSphere ∞)
theorem spinSphericalPort_closed (ct:B.core⊆c.target) (j:J):IsClosed (spinSphericalPort B c j):=
  ((B.circle_compact j).image_of_continuousOn (c.symm.toOpenPartialHomeomorph.continuousOn.mono ((B.circle_inside j).trans ct))).isClosed
omit [T2Space Y] in
theorem spinSphericalPort_connected (ct:B.core⊆c.target) (j:J):IsConnected (spinSphericalPort B c j):=
  (B.circle_connected j).image _ (c.symm.toOpenPartialHomeomorph.continuousOn.mono ((B.circle_inside j).trans ct))
omit [T2Space Y] in
theorem spinSphericalPort_apart (ct:B.core⊆c.target) (i j:J) (ij:i≠j):Disjoint (spinSphericalPort B c i) (spinSphericalPort B c j):=by
  apply disjoint_left.mpr
  rintro y ⟨z,zi,rfl⟩ ⟨w,wj,eq⟩
  have wz:w=z:=c.symm.toOpenPartialHomeomorph.injOn (ct (B.circle_inside j wj)) (ct (B.circle_inside i zi)) eq
  exact disjoint_left.mp (B.circle_separated i j ij) zi (wz ▸ wj)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinSphericalPort_closed
#print axioms TwoAxisHelicoid.Paper.spinSphericalPort_connected
#print axioms TwoAxisHelicoid.Paper.spinSphericalPort_apart
