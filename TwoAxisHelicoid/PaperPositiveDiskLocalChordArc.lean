import TwoAxisHelicoid.PaperOpenPhysicalPatchParameters
import TwoAxisHelicoid.PaperPhysicalDiskComponentPaths
import TwoAxisHelicoid.PaperUniformBoundedGaussBilipschitz
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

/-- A curvature bound on short intrinsic paths gives a chord-arc estimate
on a full extrinsic component of the actual embedded positive leaf.
The component radius is a universal fraction of the physical scale. -/
theorem positive_disk_intrinsically_bounded_chord_arc :
    ∃ c:ℝ,0<c ∧ 80*c<1/32 ∧ ∀ (Z:ℂ→E3)
    (_geo:∀z∈complexUnitDisk,HarmonicAt Z z ∧
      (inner ℝ (fderiv ℝ Z z 1) (fderiv ℝ Z z I)=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) ∧ Injective (fderiv ℝ Z z))
    (_emb:Topology.IsEmbedding (fun q:cm1OpenDisk 1=>Z q))(m:E3)(_unit:‖m‖=1)
    (_closedSide:∀z∈closure (range (fun q:cm1OpenDisk 1=>Z q)),0 < inner ℝ z m → z∈range (fun q:cm1OpenDisk 1=>Z q))
    (p:cm1OpenDisk 1)(d:ℝ),0<d → d < inner ℝ (Z p) m →
    (∀q:cm1OpenDisk 1,HasShortPhysicalPath (fun t:cm1OpenDisk 1=>Z t) p q (d*(1/32)) → d*surfaceCurvatureScale (physicalDiskCartesian Z) q≤2) →
    ∀q∈connectedComponentIn ((fun t:cm1OpenDisk 1=>Z t) ⁻¹' ball (Z p) (c*d)) p,
      HasShortPhysicalPath (fun t:cm1OpenDisk 1=>Z t) p q (80*dist (Z q) (Z p)) ∧ d*surfaceCurvatureScale (physicalDiskCartesian Z) q≤2:=by
  obtain ⟨δ,dp,dr,bilip⟩:=bounded_gauss_patches_uniform_bilipschitz_subdisk
  refine ⟨δ/4,by positivity,by linarith,?_⟩
  intro Z geo emb m unit closedSide p d dpos room cur
  obtain ⟨X,G,zero,an,data,im,_⟩:=positive_leaf_normalized_curvature_chart Z geo emb m unit closedSide p
    (LinearIsometryEquiv.refl ℝ E3) dpos room cur
  let H:=coordinateToEuclidean ∘ X
  let Y(z:ℂ):E3:=Z p+d • H z
  have der(z:ℂ)(hz:z∈ball (0:ℂ) (1/4096)):HasFDerivAt H (coordinateToEuclidean.comp (nullRealDerivative (finiteGaussTriple (G z) 1))) z:=
    coordinateToEuclidean.hasFDerivAt.comp z (data z hz).2
  obtain ⟨ax,_,reg⟩:=actual_finite_gauss_primitive_regular isOpen_ball an (fun z hz=>(data z hz).2)
  have smoothZ(q:cm1OpenDisk 1):ContDiffAt ℝ ∞ Z q:=by
    have eq:coordinateToEuclidean ∘ (surfaceCartesianEquiv ∘ Z)=Z:=funext fun _=>surfaceEuclidean_toCartesian _
    rw [←eq]
    apply coordinateToEuclidean.contDiff.contDiffAt.comp
    apply contDiffAt_pi.mpr
    intro j
    exact (_root_.HarmonicAt.analyticAt (((geo q q.property).1.comp_CLM surfaceCartesianEquiv.toContinuousLinearMap).comp_CLM (ContinuousLinearMap.proj j))).contDiffAt
  have dataY(z:ℂ)(hz:z∈ball (0:ℂ) (1/4096)):ContDiffAt ℝ ∞ Y z ∧ Injective (fderiv ℝ Y z):=by
    have hs:ContDiffAt ℝ ∞ H z:=coordinateToEuclidean.contDiff.contDiffAt.comp z (ax z hz).contDiffAt
    have dh:=coordinateToEuclidean.hasFDerivAt.comp z ((ax z hz).differentiableAt.hasFDerivAt)
    have dy:HasFDerivAt Y (d • coordinateToEuclidean.comp (fderiv ℝ X z)) z:=(dh.const_smul d).const_add _
    refine ⟨contDiffAt_const.add (hs.const_smul d),?_⟩
    rw [dy.fderiv]
    intro v w e
    apply (reg z hz).1
    apply surfaceCartesianEquiv.symm.injective
    exact (smul_right_injective _ dpos.ne') e
  obtain ⟨f,ys,cf,fo⟩:=embedded_regular_disk_patch_parameter isOpen_ball emb (fun q=>⟨smoothZ q,(geo q q.property).2.2⟩) dataY im
  have dsub:closedBall (0:ℂ) δ⊆ball 0 (1/4096):=closedBall_subset_ball dr
  have distEq(u v:ℂ)(hu:u∈closedBall (0:ℂ) δ)(hv:v∈closedBall (0:ℂ) δ):dist (Z (f u)) (Z (f v))=d*dist (H u) (H v):=by
    rw [ys u (dsub hu),ys v (dsub hv)]
    change dist (Z p+d • H u) (Z p+d • H v)=_
    rw [dist_add_left,dist_smul₀,Real.norm_of_nonneg dpos.le]
  have bi(u:ℂ)(hu:u∈closedBall (0:ℂ) δ)(v:ℂ)(hv:v∈closedBall (0:ℂ) δ):
      d/4*dist u v≤dist (Z (f u)) (Z (f v)) ∧ dist (Z (f u)) (Z (f v))≤(20*d)*dist u v:=by
    have b:=bilip G H 1 (by norm_num) an (fun z hz=>(data z hz).1) (fun z hz=>by simpa using der z hz) u hu v hv
    rw [distEq u v hu hv]
    constructor
    · calc
        _ = d*((1/4)*dist u v):=by ring
        _ ≤ _:=mul_le_mul_of_nonneg_left b.1 dpos.le
    · calc
        _ ≤ d*((20*1)*dist u v):=mul_le_mul_of_nonneg_left b.2 dpos.le
        _ = _:=by ring
  have f0:f 0=p:=by
    apply emb.injective
    simpa [Y,H,zero] using ys 0 (mem_ball_self (by norm_num))
  have trap:=physical_patch_traps_component_with_short_chords (fun q:cm1OpenDisk 1=>Z q) f dp
    (div_pos dpos (by norm_num)) (mul_pos (by norm_num : (0:ℝ)<20) dpos) f0 (cf.mono dsub)
    (fo _ isOpen_ball (ball_subset_ball dr.le)) bi
  intro q qmem
  have e:δ/4*d=d/4*δ:=by ring
  rw [e] at qmem
  have path:=trap q qmem
  have ratio:20*d/(d/4)=80:=by field_simp;ring
  rw [ratio] at path
  refine ⟨path,cur q ?_⟩
  obtain ⟨γ,k,cap,lip⟩:=path
  have near:dist (Z q) (Z p)<d/4*δ:=connectedComponentIn_subset ((fun t:cm1OpenDisk 1=>Z t) ⁻¹' ball (Z p) (d/4*δ)) p qmem
  refine ⟨γ,k,cap.trans ?_,lip⟩
  change 80*dist (Z q) (Z p)≤_
  calc
    _ ≤ 80*(d/4*δ):=by linarith
    _ = d*(20*δ):=by ring
    _ ≤ _:=mul_le_mul_of_nonneg_left (by linarith) dpos.le
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.positive_disk_intrinsically_bounded_chord_arc
