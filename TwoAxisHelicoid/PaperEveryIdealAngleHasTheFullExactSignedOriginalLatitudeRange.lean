import TwoAxisHelicoid.PaperFullLatitudeIntervalInEachIdealFiber
import TwoAxisHelicoid.PaperMarkedUnitConcentrationProducesGenuineJointIdealPole
import TwoAxisHelicoid.PaperAllIdealAnglesFullEquatorAndOnlyTruePoleNormals
import TwoAxisHelicoid.PaperAConcentratedTruePoleDeterminesTheCommonEquatorOnEveryOriginalScale
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace
/-- On the hypothetical nonfillable two-axis surface, every single material
ideal angle contains the entire equator and at least one true unit pole.
The sign fixes its pole on either open half. Every latitude between that
equator and pole is present. All strictly intermediate latitudes occur
exactly along original escaping sequences carrying the same material angle. -/
theorem no_fill_every_single_ideal_angle_forces_all_exact_signed_original_latitudes
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    (j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph M ℂ){r R:ℝ}(rp:0<r)(rr:r<R)
    (atlas:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (core:IsCompact d.sourceᶜ)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (rad:Tendsto (fun x=>‖d x‖) (cocompact M) (𝓝 r))
    (cofinal:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K):
    ∃(m:E3)(g:RoundEndIdealCircle r→ℝ)(u v:RoundEndIdealCircle r),(m=e1 ∨ m=e3) ∧ Continuous g ∧ 0<g u ∧ g v<0 ∧
    ∀w:RoundEndIdealCircle r,
      (∀x:E3,‖x‖=1 → inner ℝ x m=0 → (∃b:E3,(x,b)∈idealJointSpatialGaussCluster d w N) ∧
        ∀b:E3,(x,b)∈idealJointSpatialGaussCluster d w N → b=m ∨ b= -m) ∧
      ∃n:E3,((0≤g w ∧ n=m) ∨ (g w≤0 ∧ n= -m)) ∧ (∃b:E3,(n,b)∈idealJointSpatialGaussCluster d w N) ∧
        (∀t∈Icc (0:ℝ) 1,∃y∈idealJointSpatialGaussCluster d w N,inner ℝ y.1 n=t) ∧
        ∀t∈Ioo (0:ℝ) 1,HasExactOriginalSpatialLatitudeAtIdealAngle s j d w N n t:=by
  obtain ⟨m,g,u,v,axis,ct,gu,gv,allFlat,marked⟩:=no_fill_all_marked_poles_and_every_regular_equator_use_one_true_frame
    s hs normal hS no horizontal vertical j jp d rp rr atlas core target rad cofinal
  have all:=every_ideal_angle_has_every_horizontal_direction_and_only_polar_actual_normals s hs normal hS no horizontal vertical
    j jp d rp rr atlas core target rad cofinal m allFlat
  let x:E3:=coordinateToEuclidean ![0,1,0]
  have unit:‖m‖=1:=by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [←real_inner_self_eq_norm_sq,inner_eq_dot]
    rcases axis with e|e <;> rw [e] <;> norm_num [e1,e3,dotProduct,Fin.sum_univ_three]
  have xn:‖x‖=1:=by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [←real_inner_self_eq_norm_sq,inner_eq_dot]
    norm_num [x,coordinateToEuclidean,dotProduct,Fin.sum_univ_three]
  have perp:inner ℝ x m=0:=by
    rw [inner_eq_dot]
    rcases axis with e|e <;> rw [e] <;> norm_num [x,e1,e3,coordinateToEuclidean,dotProduct,Fin.sum_univ_three]
  refine ⟨m,g,u,v,axis,ct,gu,gv,?_⟩
  intro w
  refine ⟨all w,?_⟩
  obtain ⟨b,bt⟩:=(all w x xn perp).1
  rcases marked w with plus|minus
  · have pole:=marked_curvature_concentration_at_an_actual_unit_pole_gives_joint_ideal_member s normal j jp d rr target core rad w cofinal unit plus.2
    exact ⟨m,Or.inl ⟨plus.1,rfl⟩,pole,a_joint_pole_and_equatorial_member_force_every_physical_latitude_at_that_angle s normal j jp d rp rr target w cofinal unit ⟨(x,b),bt,perp⟩ pole⟩
  · have nunit:‖-m‖=1:=(norm_neg m).trans unit
    have qzero:inner ℝ x (-m)=0:=by rw [inner_neg_right,perp,neg_zero]
    have pole:=marked_curvature_concentration_at_an_actual_unit_pole_gives_joint_ideal_member s normal j jp d rr target core rad w cofinal nunit minus.2
    exact ⟨-m,Or.inr ⟨minus.1,rfl⟩,pole,a_joint_pole_and_equatorial_member_force_every_physical_latitude_at_that_angle s normal j jp d rp rr target w cofinal nunit ⟨(x,b),bt,qzero⟩ pole⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.no_fill_every_single_ideal_angle_forces_all_exact_signed_original_latitudes
