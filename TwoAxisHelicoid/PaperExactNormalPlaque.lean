import TwoAxisHelicoid.PaperCompactTransverseRoot
import TwoAxisHelicoid.PaperProjectionMatchedPlaque

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology ContDiff RealInnerProductSpace
variable {M Z:Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [TopologicalSpace Z] [T2Space Z]
    {Y:M→Fin 3→ℝ} {N:M→E3} {p:M} {B r:ℝ}

/-- On one actual retained tangent sheet, physical approximation and a small tilt give an exact graph in the prescribed varying normal direction. Heights are continuous and each intersection in the chosen height window is unique. -/
theorem exact_normal_section_of_retained_plaque (G:UniformTangentGraph Y N p B r)
    (unit:‖N p‖=1) {K:Set Z} (cK:IsCompact K) {h:ℝ} (hp:0<h) (room:h<r/2)
    (X V:Z→E3) (cx:ContinuousOn X K) (cv:ContinuousOn V K)
    (trans:∀ z∈K,1/2≤|⟪V z,N p⟫|)
    (tilt:∀ z∈K,‖(normalReferencePlane (N p)).orthogonalProjectionOnto (V z)‖≤1/8)
    (base:∀ z∈K,
      let w:=(normalReferencePlane (N p)).orthogonalProjectionOnto (X z-coordinateToEuclidean (Y p))
      w∈ball 0 (r/4) ∧ dist (coordinateToEuclidean (Y (G.parameter w))) (X z)≤h/4) :
    ∃ u:Z→ℝ,∃ f:Z→M,ContinuousOn u K ∧ ContinuousOn f K ∧ ∀ z∈K,
      u z∈Icc (-h) h ∧ f z∈G.parameter '' ball 0 r ∧
      coordinateToEuclidean (Y (f z))=X z+u z • V z ∧
      ∀ t∈Icc (-h) h,∀ q∈G.parameter '' ball 0 r,coordinateToEuclidean (Y q)=X z+t • V z →
        t=u z ∧ q=f z := by
  let W:=normalReferencePlane (N p)
  let π:=W.orthogonalProjectionOnto
  let o:=coordinateToEuclidean (Y p)
  let H:=coordinateToEuclidean ∘ Y ∘ G.parameter
  let raw:=fun z=>π (X z-o)
  let proj:=fun z=>π (V z)
  let D:=fun z=>⟪V z,N p⟫
  let J:=Icc (-h) h
  let w:=fun q:ℝ×Z=>raw q.2+q.1 • proj q.2
  let F:=fun q:ℝ×Z=>⟪H (w q)-X q.2,N p⟫/D q.2
  have d0 (z:Z) (hz:z∈K):D z≠0:=by
    intro d
    have bound:=trans z hz
    change 1/2≤|D z| at bound
    rw [d,abs_zero] at bound
    norm_num at bound
  have norm_t (t:ℝ) (ht:t∈J):|t|≤h:=abs_le.mpr ht
  have wr (q:ℝ×Z) (hq:q∈J ×ˢ K):w q∈ball 0 r:=by
    have s:=norm_add_le (raw q.2) (q.1 • proj q.2)
    have b:‖raw q.2‖<r/4:=mem_ball_zero_iff.mp (base q.2 hq.2).1
    rw [norm_smul,Real.norm_eq_abs] at s
    have T:‖proj q.2‖≤1/8:=tilt q.2 hq.2
    have bd:=mul_le_mul (norm_t _ hq.1) T (norm_nonneg _) hp.le
    exact mem_ball_zero_iff.mpr (by change ‖raw q.2+q.1 • proj q.2‖<r; linarith)
  have cx':ContinuousOn (fun q:ℝ×Z=>X q.2) (J ×ˢ K):=cx.comp continuous_snd.continuousOn (fun _ h=>h.2)
  have cv':ContinuousOn (fun q:ℝ×Z=>V q.2) (J ×ˢ K):=cv.comp continuous_snd.continuousOn (fun _ h=>h.2)
  have cw:ContinuousOn w (J ×ˢ K):=(π.continuous.comp_continuousOn (cx'.sub continuousOn_const)).add
    (continuous_fst.continuousOn.smul (π.continuous.comp_continuousOn cv'))
  have cs:ContinuousOn H (ball 0 r):=fun _ hz=>(G.smooth _ hz).continuousAt.continuousWithinAt
  have cF:ContinuousOn F (J ×ˢ K):=(((cs.comp cw wr).sub cx').inner continuousOn_const).div
    (cv'.inner continuousOn_const) (fun _ h=>d0 _ h.2)
  have sH (u v:W) (hu:u∈ball 0 r) (hv:v∈ball 0 r):‖H u-H v‖≤2*‖u-v‖:=by
    have op (z:W) (hz:z∈ball 0 r):‖fderiv ℝ H z‖≤2:=ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (G.speed z hz)
    exact (convex_ball (0:W) r).norm_image_sub_le_of_norm_fderiv_le (fun z hz=>(G.smooth z hz).differentiableAt (by simp)) op hv hu
  have start (z:Z) (hz:z∈K):|F (0,z)|≤h/2:=by
    change |⟪H (raw z+(0:ℝ) • proj z)-X z,N p⟫/D z|≤h/2
    rw [zero_smul,add_zero,abs_div]
    apply (div_le_iff₀ (abs_pos.mpr (d0 z hz))).mpr
    have b:=abs_real_inner_le_norm (H (raw z)-X z) (N p)
    rw [unit,mul_one] at b
    have ne:= (base z hz).2
    change dist (H (raw z)) (X z)≤h/4 at ne
    rw [dist_eq_norm] at ne
    have Dbd:1/2≤|D z|:=trans z hz
    nlinarith [mul_le_mul_of_nonneg_left Dbd (show 0≤h/2 by positivity)]
  have lip (z:Z) (hz:z∈K) (a:ℝ) (ha:a∈J) (b:ℝ) (hb:b∈J):|F (a,z)-F (b,z)|≤1/2*|a-b|:=by
    change |⟪H (w (a,z))-X z,N p⟫/D z-⟪H (w (b,z))-X z,N p⟫/D z|≤_
    have cancel:(H (w (a,z))-X z)-(H (w (b,z))-X z)=H (w (a,z))-H (w (b,z)):=by abel
    rw [←sub_div,←inner_sub_left,cancel,abs_div]
    apply (div_le_iff₀ (abs_pos.mpr (d0 z hz))).mpr
    have inn:=abs_real_inner_le_norm (H (w (a,z))-H (w (b,z))) (N p)
    rw [unit,mul_one] at inn
    have li:=sH (w (a,z)) (w (b,z)) (wr _ ⟨ha,hz⟩) (wr _ ⟨hb,hz⟩)
    have wd:w (a,z)-w (b,z)=(a-b) • proj z:=by change (raw z+a • proj z)-(raw z+b • proj z)=(a-b) • proj z; rw [sub_smul]; abel
    rw [wd,norm_smul,Real.norm_eq_abs] at li
    have Dbd:1/2≤|D z|:=trans z hz
    have T:‖proj z‖≤1/8:=tilt z hz
    nlinarith [mul_le_mul_of_nonneg_left Dbd (show 0≤1/2*|a-b| by positivity),
      mul_le_mul_of_nonneg_left T (abs_nonneg (a-b))]
  obtain ⟨u,cu,roots⟩:=compact_transverse_contraction_root cK hp.le F cF start lip
  let f:=fun z=>G.parameter (w (u z,z))
  have cw':ContinuousOn (fun z=>w (u z,z)) K:=cw.comp (cu.prodMk continuousOn_id) (fun z hz=>⟨(roots z hz).1,hz⟩)
  have cf:ContinuousOn f K:=G.continuous.comp cw' (fun z hz=>wr _ ⟨(roots z hz).1,hz⟩)
  refine ⟨u,f,cu,cf,?_⟩
  intro z hz
  obtain ⟨hu,root,unique⟩:=roots z hz
  have frame (t:ℝ):π (X z+t • V z-o)=w (t,z):=by
    have alg:X z+t • V z-o=(X z-o)+t • V z:=by abel
    rw [alg,map_add,map_smul]
  have resid (t:ℝ) : F (t,z)=t ↔ ⟪H (w (t,z))-(X z+t • V z),N p⟫=0:=by
    change ⟪H (w (t,z))-X z,N p⟫/D z=t ↔ _
    rw [div_eq_iff (d0 z hz)]
    have alg:H (w (t,z))-(X z+t • V z)=(H (w (t,z))-X z)-t • V z:=by abel
    rw [alg,inner_sub_left (H (w (t,z))-X z) (t • V z),real_inner_smul_left,sub_eq_zero]
  have pos (t:ℝ) (ht:t∈J) (root':F (t,z)=t):H (w (t,z))=X z+t • V z:=by
    let e:=H (w (t,z))-(X z+t • V z)
    have ort:⟪e,N p⟫=0:=(resid t).mp root'
    have pr:π e=0:=by
      have eq:e=(H (w (t,z))-o)-(X z+t • V z-o):=by dsimp [e];abel
      have basePr:π (H (w (t,z))-o)=w (t,z):=G.projection _ (wr (t,z) ⟨ht,hz⟩)
      rw [eq,map_sub,basePr,frame,sub_self]
    have projid:=normalReferencePlane_projection unit e
    change ((π e:W):E3)=_ at projid
    rw [pr,fixedNormalProjection_apply,projectedTangentVelocity,ort,zero_smul,sub_zero] at projid
    exact sub_eq_zero.mp projid.symm
  refine ⟨hu,⟨w (u z,z),wr _ ⟨hu,hz⟩,rfl⟩,pos _ hu root,?_⟩
  rintro t ht q ⟨v,hv,rfl⟩ eq
  have he:H v=X z+t • V z:=eq
  have cell:v=w (t,z):=by
    calc v = π (H v-o):=(G.projection _ hv).symm
         _ = w (t,z):=by rw [he,frame]
  have fin:t=u z:=unique t ht ((resid t).mpr (by rw [←cell,he,sub_self,inner_zero_left]))
  exact ⟨fin,congrArg G.parameter (by rw [cell,fin])⟩

end TwoAxisHelicoid.Paper
