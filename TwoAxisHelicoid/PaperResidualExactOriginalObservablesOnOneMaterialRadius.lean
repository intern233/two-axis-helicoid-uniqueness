import TwoAxisHelicoid.PaperResidualActualDirectionsAndNormalsOnOneExactMaterialRadius
import TwoAxisHelicoid.PaperRadialIntervalExactIntermediateValues
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology ContDiff Manifold RealInnerProductSpace

def HasExactOriginalScalarOnOneMaterialRadius
    (s:PaperSurface){M:Set E3}(j:s.carrier≃ₜM)(d:OpenPartialHomeomorph M ℂ)
    {r:ℝ}(w:RoundEndIdealCircle r)(N:E3→E3)(H:E3×E3→ℝ)(t:ℝ):Prop:=
  let X:=coordinateToEuclidean ∘ s.position
  ∃y∈idealJointSpatialGaussCluster d w N,H y=t ∧
    ∃(c:ℕ→ℝ)(p:ℕ→s.carrier),(∀k,r<c k ∧ j (p k)∈d.source ∧
      d (j (p k))=roundIdealRadialPoint w (c k) ∧ H (physicalDirectionGaussPair N (X (p k)))=t) ∧
      Tendsto c atTop (𝓝 r) ∧ Tendsto (fun k=>‖X (p k)‖) atTop atTop ∧
      Tendsto (fun k=>physicalDirectionGaussPair N (X (p k))) atTop (𝓝 y)

/-- On one residual set of angles, all continuous measurements and
all their strict intermediate cluster levels occur exactly on the
single straight material radius, at genuine escaping surface points. -/
theorem residual_ideal_angles_have_all_exact_intermediate_observables_on_their_single_material_radius
    (s:PaperSurface){M:Set E3}{N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    (j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph M ℂ){r R:ℝ}(rp:0<r)(rr:r<R)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (base:RoundEndIdealCircle r)(cofinal:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K):
    ∃G:Set (RoundEndIdealCircle r),IsGδ G ∧ Dense G ∧ ∀w∈G,∀y q:E3×E3,
      y∈idealJointSpatialGaussCluster d w N → q∈idealJointSpatialGaussCluster d w N →
      ∀H:E3×E3→ℝ,Continuous H → ∀t:ℝ,H y<t → t<H q →
        HasExactOriginalScalarOnOneMaterialRadius s j d w N H t:=by
  let X:=coordinateToEuclidean ∘ s.position
  obtain ⟨h,rh,hR,away,G,gd,de,maximal⟩:=residual_ideal_angles_realize_the_entire_joint_fiber_on_the_single_exact_material_radius s normal j jp d rp rr target base cofinal
  refine ⟨G,gd,de,?_⟩
  intro w gw y q my mq H ch t lower upper
  obtain ⟨a,pa,ap,al,_,la⟩:=(maximal w gw y).mp my
  obtain ⟨b,pb,bp,bl,_,lb⟩:=(maximal w gw q).mp mq
  let Z:=roundIdealRadialPoint w
  have cv:Continuous Z:=(continuous_id.div_const r).smul continuous_const
  have zn(k:ℝ)(inK:k∈Ioo r h):‖Z k‖=k:=roundIdealRadialPoint_norm rp w (rp.trans inK.1)
  have zt(k:ℝ)(inK:k∈Ioo r h):Z k∈d.target:=by rw [target];exact ⟨(zn k inK).symm ▸ inK.1,(zn k inK).symm ▸ inK.2.trans_le hR⟩
  have nx(k:ℝ)(inK:k∈Ioo r h):0<‖(d.symm (Z k):E3)‖:=away _ (by rw [zn k inK];exact inK.1) (by rw [zn k inK];exact inK.2)
  let Y:=fun k:ℝ=>physicalDirectionGaussPair N (d.symm (Z k))
  have cx:ContinuousOn (fun k:ℝ=>(d.symm (Z k):E3)) (Ioo r h):=
    continuous_subtype_val.comp_continuousOn (d.continuousOn_symm.comp cv.continuousOn zt)
  have cy:ContinuousOn Y (Ioo r h):=by
    apply ContinuousOn.prodMk
    · exact (cx.norm.inv₀ (fun k hk=>(nx k hk).ne')).smul cx
    · exact normal.continuous.comp cx (fun k _=>(d.symm (Z k)).property)
  have eqY(k:ℝ)(p:s.carrier)(dp:j p∈d.source)(pos:d (j p)=Z k):Y k=physicalDirectionGaussPair N (X p):=by
    change physicalDirectionGaussPair N (d.symm (Z k))=_
    rw [←pos,d.left_inv dp,jp];rfl
  have fa:Tendsto ((H ∘ Y) ∘ a) atTop (𝓝 (H y)):=
    ((ch.tendsto y).comp la).congr' (.of_forall (fun k=>congrArg H (eqY _ _ (ap k).2.2.1 (ap k).2.2.2).symm))
  have fb:Tendsto ((H ∘ Y) ∘ b) atTop (𝓝 (H q)):=
    ((ch.tendsto q).comp lb).congr' (.of_forall (fun k=>congrArg H (eqY _ _ (bp k).2.2.1 (bp k).2.2.2).symm))
  obtain ⟨c,cs,cl⟩:=along_one_real_radius_all_strict_intermediate_levels_occur_exactly rh (ch.comp_continuousOn cy) (fun k=>(ap k).1) (fun k=>(bp k).1) al bl fa fb lower upper
  have inside(i:ℕ):c i∈Ioo r h:=⟨(cs i).1,(cs i).2.1⟩
  let p:=fun i=>j.symm (d.symm (Z (c i)))
  have idj(i:ℕ):j (p i)=d.symm (Z (c i)):=j.apply_symm_apply _
  have idx(i:ℕ):X (p i)=(d.symm (Z (c i)):E3):=(jp _).symm.trans (congrArg Subtype.val (idj i))
  have dp(i:ℕ):j (p i)∈d.source:=idj i ▸ d.map_target (zt _ (inside i))
  have idd(i:ℕ):d (j (p i))=Z (c i):=by rw [idj,d.right_inv (zt _ (inside i))]
  have e(i:ℕ):H (physicalDirectionGaussPair N (X (p i)))=t:=by rw [←eqY _ _ (dp i) (idd i)];exact (cs i).2.2
  have edge:Z r=(w:ℂ):=by change (r/r) • (w:ℂ)=(w:ℂ);rw [div_self rp.ne',one_smul]
  have ang:Tendsto (Z ∘ c) atTop (𝓝 (w:ℂ)):=by simpa only [edge] using (cv.tendsto r).comp cl
  have zl:Tendsto (Z ∘ c) atTop (𝓝[{z:ℂ|r<‖z‖}] (w:ℂ)):=tendsto_nhdsWithin_iff.mpr
    ⟨ang,.of_forall fun k=>by change r<‖Z (c k)‖;rw [zn _ (inside k)];exact (inside k).1⟩
  have inf:Tendsto (fun k=>‖X (p k)‖) atTop atTop:=by
    simpa only [idx,Function.comp_def] using (approaching_fixed_round_ideal_angle_escapes_in_physical_space s j jp d w cofinal).comp zl
  let seq:=fun k=>physicalDirectionGaussPair N (X (p k))
  have sp(i:ℕ):seq i∈(sphere (0:E3) 1) ×ˢ (sphere (0:E3) 1):=by
    have pos:=nx _ (inside i)
    rw [show seq i=physicalDirectionGaussPair N (d.symm (Z (c i))) by simp only [seq,idx]]
    constructor
    · apply mem_sphere_zero_iff_norm.mpr
      change ‖‖(d.symm (Z (c i)):E3)‖⁻¹ • (d.symm (Z (c i)):E3)‖=1
      rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr pos).le,inv_mul_cancel₀ pos.ne']
    · exact mem_sphere_zero_iff_norm.mpr (normal.unit _ (d.symm (Z (c i))).property)
  obtain ⟨v,_,k,inc,lim⟩:=((isCompact_sphere (0:E3) 1).prod (isCompact_sphere (0:E3) 1)).tendsto_subseq sp
  have mem:v∈idealJointSpatialGaussCluster d w N:=by
    apply (maximal w gw v).mpr
    exact ⟨c ∘ k,p ∘ k,fun i=>⟨(inside _).1,(inside _).2,dp _,idd _⟩,cl.comp inc.tendsto_atTop,inf.comp inc.tendsto_atTop,lim⟩
  exact ⟨v,mem,tendsto_nhds_unique ((ch.tendsto v).comp lim) (tendsto_const_nhds.congr' (.of_forall (fun i=>(e (k i)).symm))),
    c ∘ k,p ∘ k,fun i=>⟨(inside _).1,dp _,idd _,e _⟩,cl.comp inc.tendsto_atTop,inf.comp inc.tendsto_atTop,lim⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.residual_ideal_angles_have_all_exact_intermediate_observables_on_their_single_material_radius
