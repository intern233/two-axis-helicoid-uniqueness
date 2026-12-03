import TwoAxisHelicoid.PuncturedCompactJordanSide
import TwoAxisHelicoid.PrescribedPlanarSchoenflies
import TwoAxisHelicoid.PlaneCircleWinding
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology
open scoped Topology
noncomputable section

/-- An actual winding-one boundary in a chart containing no zeros of
the physical projection must surround the missing point. The compact
side on the punctured compact surface therefore contains every point
outside the chart, not merely an unspecified nonempty compact part. -/
theorem physical_winding_one_circle_bounds_full_core {N : Type*} [TopologicalSpace N]
    [T2Space N] [CompactSpace N] {o:N} (j:ℂ→N) (chart:IsOpenEmbedding j)
    (Z : {q:N // q≠o}→ℂ) (cont:Continuous Z)
    (noZero:∀ q:{q:N // q≠o},q.val∈range j → Z q≠0)
    (γ: sphere (0:ℂ) 1→ℂ) (emb:IsEmbedding γ)
    (away:∀ z,j (γ z)≠o) {r:ℝ} (rp:0<r)
    (circle:∀ z:sphere (0:ℂ) 1,Z ⟨j (γ z),away z⟩=r • z.val) :
    ∃ K:Set {q:N // q≠o},IsCompact K ∧
      (∀ p:{q:N // q≠o},p.val∉range j → p∈interior K) ∧
      (∀ p∈frontier K,∃ z:sphere (0:ℂ) 1,j (γ z)=p.val) := by
  classical
  obtain ⟨T,par⟩:=planar_schoenflies_between_parametrizations Subtype.val γ IsEmbedding.subtypeVal emb
  let k:=j ∘ T
  have ek : IsOpenEmbedding k := chart.comp T.isOpenEmbedding
  let D:=k '' closedBall (0:ℂ) 1
  let O:=k '' ball (0:ℂ) 1
  have cD : IsCompact D := (isCompact_closedBall _ _).image ek.continuous
  have oO : IsOpen O := ek.isOpenMap _ isOpen_ball
  have od : O⊆D := image_mono ball_subset_closedBall
  have kpar (z:sphere (0:ℂ) 1): k z=j (γ z) := congrArg j (par z)
  have onEdge (x:N) (xd:x∈D) (xo:x∉O) : ∃ z:sphere (0:ℂ) 1,j (γ z)=x := by
    obtain ⟨w,closed,rfl⟩:=xd
    have reach : w∉ball (0:ℂ) 1 := fun hw => xo ⟨w,hw,rfl⟩
    have ws : w∈sphere (0:ℂ) 1:=by
      rw [mem_sphere_zero_iff_norm]
      exact (mem_closedBall_zero_iff.mp closed).antisymm (le_of_not_gt fun less => reach (mem_ball_zero_iff.mpr less))
    exact ⟨⟨w,ws⟩,(kpar ⟨w,ws⟩).symm⟩
  have noMissingImpossible (miss:o∉D) : False := by
    let W:=closedBall (0:ℂ) 1
    have safe (w:W) : k w≠o := fun eq => miss ⟨w,w.property,eq⟩
    let lift:W→{q:N // q≠o}:=fun w => ⟨k w,safe w⟩
    have cl : Continuous lift := (ek.continuous.comp continuous_subtype_val).subtype_mk _
    let F:=fun w:ℂ => if hw:w∈W then planeOrientationDirection (Z (lift ⟨w,hw⟩)) else 0
    have cf : ContinuousOn F W := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      have cd : Continuous (fun w:W => planeOrientationDirection (Z (lift w))) := by
        apply continuous_iff_continuousAt.mpr
        intro w
        exact (planeOrientationDirection_continuousAt (noZero (lift w) ⟨T w,rfl⟩)).comp
          (f:=fun w:W => Z (lift w)) (cont.comp cl).continuousAt
      apply cd.congr
      intro w
      simp [F,w.property]
    have degree:=disk_boundary_winding_zero (p:=0) (r:=1) (by norm_num) cf
    have sphereMap (x:OrientationCircle) : F (orientationRay x)=x := by
      let z : sphere (0:ℂ) 1 := ⟨orientationRay x,mem_sphere_zero_iff_norm.mpr (orientationRay_norm x)⟩
      have hz : orientationRay x∈W := mem_closedBall_zero_iff.mpr (orientationRay_norm x).le
      have same : lift ⟨orientationRay x,hz⟩=⟨j (γ z),away z⟩ := Subtype.ext (kpar z)
      rw [show F (orientationRay x)=planeOrientationDirection (Z (lift ⟨orientationRay x,hz⟩)) by simp [F,hz],
        same,circle z]
      exact planeOrientationDirection_scaled_ray rp x
    have right : (fun x:OrientationCircle => F (0+(1:ℝ) • orientationRay x))=id := by funext x;simp [sphereMap]
    rw [right] at degree
    exact zero_ne_one (degree.unique orientationCircle_degree_id)
  have pointD : o∈D := by_contra noMissingImpossible
  have pointO : o∈O := by
    by_contra miss
    obtain ⟨z,eq⟩:=onEdge _ pointD miss
    exact away z eq
  let K:Set {q:N // q≠o}:=Subtype.val ⁻¹' Oᶜ
  have ck : IsCompact K := compact_lift_away_from_point oO.isClosed_compl.isCompact (not_not.mpr pointO)
  have safeInside (q:{q:N // q≠o}) (outside : q.val∉D) : q∈interior K := by
    apply mem_interior_iff_mem_nhds.mpr
    have nh:=((cD.isClosed.isOpen_compl).preimage (continuous_subtype_val (p:=fun x:N=>x≠o))).mem_nhds outside
    exact mem_of_superset nh fun t ht => fun inO => ht (od inO)
  refine ⟨K,ck,?_,?_⟩
  · intro p pj
    apply safeInside p
    rintro ⟨w,_,eq⟩
    exact pj ⟨T w,eq⟩
  · intro p hp
    have inside : p∈K := ck.isClosed.closure_eq ▸ hp.1
    have pd : p.val∈D := by_contra fun miss => hp.2 (safeInside p miss)
    exact onEdge _ pd inside
end
end TwoAxisHelicoid.Paper
