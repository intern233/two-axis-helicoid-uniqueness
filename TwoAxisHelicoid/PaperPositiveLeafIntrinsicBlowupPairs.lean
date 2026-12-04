import TwoAxisHelicoid.PaperIntrinsicPhysicalPointSelection
import TwoAxisHelicoid.PaperPositiveDiskLocalChordArc
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace
/-- Starting at any curved point, normalized blowup pairs are accessible
within a specified physical distance on the same disk. The controlled
intrinsic radius can be arbitrarily many curvature lengths. -/
theorem positive_disk_physical_blowup_pair_selection (Z:ℂ→E3)
    (geo:∀z∈complexUnitDisk,HarmonicAt Z z ∧
      (inner ℝ (fderiv ℝ Z z 1) (fderiv ℝ Z z I)=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) ∧ Injective (fderiv ℝ Z z))
    (emb:Topology.IsEmbedding (fun q:cm1OpenDisk 1=>Z q))(m:E3)(unit:‖m‖=1)
    (closedSide:∀z∈closure (range (fun q:cm1OpenDisk 1=>Z q)),0 < inner ℝ z m → z∈range (fun q:cm1OpenDisk 1=>Z q))
    (p:cm1OpenDisk 1){H:ℝ}(hp:0<H)
    (kp:0<surfaceCurvatureScale (physicalDiskCartesian Z) p)
    (room:2*H/surfaceCurvatureScale (physicalDiskCartesian Z) p < inner ℝ (Z p) m):
    let K:=surfaceCurvatureScale (physicalDiskCartesian Z)
    ∃q:cm1OpenDisk 1,K p≤K q ∧ HasShortPhysicalPath (fun t:cm1OpenDisk 1=>Z t) p q (2*H/K p) ∧
      ∀z:cm1OpenDisk 1,HasShortPhysicalPath (fun t:cm1OpenDisk 1=>Z t) q z (H/K q) → K z≤2*K q:=by
  intro K
  let C:=32*H
  have cp:0<C:=mul_pos (by norm_num) hp
  let score(q:cm1OpenDisk 1):ℝ:=K q/C
  have id16(q:cm1OpenDisk 1)(pos:0<K q):(score q)⁻¹/16=2*H/K q:=by dsimp [score,C];field_simp;ring
  have id32(q:cm1OpenDisk 1)(pos:0<K q):(score q)⁻¹/32=H/K q:=by dsimp [score,C];field_simp
  obtain ⟨_,_,_,reg,mini,_⟩:=actual_conformal_disk_curvature_geometry Z geo
  have ck:Continuous K:=surfaceCurvatureScale_continuous reg mini
  have ct:Continuous score:=ck.div_const C
  have co:=positive_closed_disk_has_compact_ball_preimage (fun q:cm1OpenDisk 1=>Z q) emb m unit closedSide p room
  have bounded:∃B:ℝ,∀q:cm1OpenDisk 1,dist (Z q) (Z p)≤(score p)⁻¹/16 → score q≤B:=by
    obtain ⟨u,_,mx⟩:=co.exists_isMaxOn (show ({q:cm1OpenDisk 1|dist (Z q) (Z p)≤2*H/K p}).Nonempty from ⟨p,by change dist (Z p) (Z p)≤2*H/K p;rw [dist_self];exact (div_pos (by positivity) kp).le⟩) ct.continuousOn
    exact ⟨score u,fun q h=>mx (id16 p kp ▸ h)⟩
  obtain ⟨q,inc,near,control⟩:=short_physical_path_curvature_selection (fun q:cm1OpenDisk 1=>Z q) score p (div_pos kp cp) bounded
  have grow:K p≤K q:=(div_le_div_iff_of_pos_right cp).mp inc
  have qpos:=kp.trans_le grow
  refine ⟨q,grow,id16 p kp ▸ near,?_⟩
  intro z path
  have k:=control z ((id32 q qpos).symm ▸ path)
  change K z/C≤2*(K q/C) at k
  rw [←mul_div_assoc] at k
  exact (div_le_div_iff_of_pos_right cp).mp k
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.positive_disk_physical_blowup_pair_selection
