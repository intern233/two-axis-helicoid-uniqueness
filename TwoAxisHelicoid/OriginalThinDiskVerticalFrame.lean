import TwoAxisHelicoid.OriginalThinBallDisks
import TwoAxisHelicoid.ThinDiskRigidFrame
import TwoAxisHelicoid.OriginalRegularBallPlaneParameter

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology
open scoped Matrix RealInnerProductSpace ContDiff Manifold

/-- The original weak positional candidate supplies genuine embedded
minimal closed disks in a literal third-coordinate thin slab. One proper
rigid motion carries the actual ball center to zero, preserving the same
carrier, compact disk closure, transverse boundary, plane parameter and
unit-normal derivative norms. No graph or curvature estimate is assumed. -/
theorem original_exterior_vertical_thin_disks
    (s : OriginalPositionallyAsymptoticHelicoid) {β : ℝ} (positive : 0<β) :
    let Y := centeredHelicoidNormalization s.axes.pitch_ne ∘ s.position
    let X := coordinateToEuclidean ∘ Y
    ∃ r B : ℝ, 0<r ∧ r≤1/100 ∧
      ∀ p : s.carrier, B≤‖X p‖ →
        ∃ (c : SurfaceEuclideanSpace)
          (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)),
          (∀ u v, T u ⬝ᵥ T v=u ⬝ᵥ v) ∧
          (∀ u v, T u ⨯₃ T v=T (u ⨯₃ v)) ∧
          let W := fun q : s.carrier => -T (surfaceCartesianEquiv c)+T (Y q)
          let Z := coordinateToEuclidean ∘ W
          let V := connectedComponentIn (X ⁻¹' ball c (2*r)) p
          IsClosedEmbedding W ∧ (∀ q, RegularImmersionChart W (chartAt ℂ q)) ∧
          (∀ q, coordinateMeanCurvature (W ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0) ∧
          (∀ q, dist (Z q) 0=dist (X q) c) ∧
          (∀ (a : s.carrier) (z v : ℂ),
            ‖fderiv ℝ (euclideanUnitChartNormal (W ∘ (chartAt ℂ a).symm)) z v‖=
            ‖fderiv ℝ (euclideanUnitChartNormal (Y ∘ (chartAt ℂ a).symm)) z v‖) ∧
          V=connectedComponentIn (Z ⁻¹' ball 0 (2*r)) p ∧
          dist (Z p) 0<r ∧ dist (Z p) 0<r/50 ∧
          IsOpen V ∧ p∈V ∧ IsCompact (closure V) ∧
          MapsTo Z V (ball 0 (2*r)) ∧
          (∀ q∈frontier V, Z q∈sphere 0 (2*r)) ∧
          (∀ q : s.carrier, dist (Z q) 0=2*r →
            ∃ a : s.carrier, q∈(chartAt ℂ a).source ∧ ∃ v : ℂ,
              ⟪coordinateToEuclidean
                (fderiv ℝ (W ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q) v),-Z q⟫≠0) ∧
          (∀ q∈closure V, |W q 2|≤β*r) ∧
          (∃ D : closedBall (0:ℂ) 1 ≃ₜ closure V,
            ∀ z, z.1∈ball (0:ℂ) 1 ↔ (D z).1∈V) ∧
          ∃ χ : Schoenflies.Plane → s.carrier, IsOpenEmbedding χ ∧
            range χ=V ∧ range χ=interior (closure V) := by
  intro Y X
  obtain ⟨r,B,rp,small,cuts⟩ := original_exterior_thin_closed_disks s positive
  obtain ⟨H,parameters⟩ := original_transverse_ball_plane_parameters s.toOriginalSmoothHelicoid
    (r := 2*r) (by positivity)
  obtain ⟨embedding,regular,minimal⟩ := physical_frame_regular_minimal s.toOriginalSmoothHelicoid
  refine ⟨r,max B (H+r),rp,small,?_⟩
  intro p far
  obtain ⟨c,a,n,_,unit,_,near,veryNear,_,transverse,openV,insideV,compact,contained,
    edge,slab,disk⟩ := cuts p ((le_max_left _ _).trans far)
  let V := connectedComponentIn (X ⁻¹' ball c (2*r)) p
  have center : H≤‖c‖ := by
    have h := norm_sub_norm_le (X p) c
    rw [← dist_eq_norm] at h
    linarith [(le_max_right B (H+r)).trans far]
  have inside : X p∈ball c (2*r) := by
    apply mem_ball.mpr
    linarith
  obtain ⟨_,_,χ,parameter,image,interior⟩ := parameters c center transverse p inside
  obtain ⟨T,ortho,cross,movedEmb,movedReg,movedMin,radius,height,radial,speed⟩ :=
    regular_minimal_surface_vertical_frame Y embedding regular minimal c n unit
  let W := fun q : s.carrier => -T (surfaceCartesianEquiv c)+T (Y q)
  let Z := coordinateToEuclidean ∘ W
  have pre (t : ℝ) : Z ⁻¹' ball 0 t=X ⁻¹' ball c t := by
    ext q
    change dist (Z q) 0<t ↔ dist (X q) c<t
    rw [radius]
  have component : V=connectedComponentIn (Z ⁻¹' ball 0 (2*r)) p := by
    rw [pre]
  have movedCut (q : s.carrier) (sphere : dist (Z q) 0=2*r) :
      ∃ b : s.carrier, q∈(chartAt ℂ b).source ∧ ∃ v : ℂ,
        ⟪coordinateToEuclidean
          (fderiv ℝ (W ∘ (chartAt ℂ b).symm) ((chartAt ℂ b) q) v),-Z q⟫≠0 := by
    obtain ⟨b,hq,v,nonzero⟩ := transverse q ((radius q).symm.trans sphere)
    refine ⟨b,hq,v,?_⟩
    rw [radial]
    exact nonzero
  refine ⟨c,T,ortho,cross,movedEmb,movedReg,movedMin,radius,speed,component,
    (radius p).trans_lt near,(radius p).trans_lt veryNear,
    openV,insideV,compact,?_,?_,movedCut,?_,disk,
    χ,parameter,image,interior⟩
  · intro q hq
    exact mem_ball.mpr ((radius q).trans_lt (contained hq))
  · intro q hq
    exact mem_sphere.mpr ((radius q).trans (edge q hq))
  · intro q hq
    rw [height]
    exact (slab q hq).1

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.original_exterior_vertical_thin_disks
