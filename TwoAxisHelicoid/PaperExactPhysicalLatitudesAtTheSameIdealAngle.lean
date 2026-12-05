import TwoAxisHelicoid.PaperActualSequencesInTheJointIdealFiber
import TwoAxisHelicoid.PaperFixedIdealExactIntermediateObservable
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- Every strict intermediate scalar level between two joint limits at
one fixed angle is attained exactly along an escaping original sequence
converging to that angle, whose physical directions and Gauss normals
also converge jointly. In particular the scalar can be spatial latitude,
normal latitude, or distance to an unoriented pair of poles. -/
theorem exact_physical_intermediate_level_with_one_genuine_joint_limit
    (s:PaperSurface){M:Set E3}{N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    (j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph M ℂ){r R:ℝ}(rp:0<r)(rr:r<R)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (w:RoundEndIdealCircle r)(cofinal:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K)
    {p q:E3×E3}(inP:p∈idealJointSpatialGaussCluster d w N)(inQ:q∈idealJointSpatialGaussCluster d w N)
    (h:E3×E3→ℝ)(ch:Continuous h){t:ℝ}(lower:h p<t)(upper:t<h q):
    let X:=coordinateToEuclidean ∘ s.position
    ∃y∈idealJointSpatialGaussCluster d w N,h y=t ∧
      ∃v:ℕ→s.carrier,(∀i,j (v i)∈d.source ∧ h (physicalDirectionGaussPair N (X (v i)))=t) ∧
        Tendsto (fun i=>d (j (v i))) atTop (𝓝 (w:ℂ)) ∧ Tendsto (fun i=>‖X (v i)‖) atTop atTop ∧
        Tendsto (fun i=>physicalDirectionGaussPair N (X (v i))) atTop (𝓝 y):=by
  intro X
  let U:Set M:={p|0<‖(p:E3)‖}
  let f:=fun p:M=>physicalDirectionGaussPair N p
  let l:=𝓝[{z:ℂ|r<‖z‖}] (w:ℂ)
  have cf:ContinuousOn f U:=by
    apply ContinuousOn.prodMk
    · exact (continuous_subtype_val.norm.continuousOn.inv₀ (fun q h=>(show 0<‖(q:E3)‖ from h).ne')).smul continuous_subtype_val.continuousOn
    · exact (normal.continuous.comp continuous_subtype_val.continuousOn (fun q _=>q.property))
  have escape:=approaching_fixed_round_ideal_angle_escapes_in_physical_space s j jp d w cofinal
  have deep:∀ᶠ z in l,d.symm z∈U:=escape.eventually (eventually_gt_atTop 0)
  have exacts:=exact_intermediate_observable_at_original_points_near_one_ideal_angle d rp rr target w f cf deep inP inQ h ch lower upper
  have normL:Tendsto (fun z:ℂ=>‖z‖) l (𝓝 r):=by
    simpa only [w.property] using ((continuous_norm.tendsto (w:ℂ)).mono_left (nhdsWithin_le_nhds (s:={z:ℂ|r<‖z‖})))
  have inner:∀ᶠ z in l,z∈d.target:=by rw [target];exact Filter.Eventually.and (show ∀ᶠ z in l,r<‖z‖ from self_mem_nhdsWithin) (normL.eventually (gt_mem_nhds rr))
  let e(i:ℕ):ℝ:=1/((i:ℝ)+1)
  have ex(i:ℕ):∃z∈d.target,h (f (d.symm z))=t ∧ dist z (w:ℂ)<e i ∧ (i:ℝ)<‖(d.symm z:E3)‖:=by
    have close:∀ᶠ z in l,z∈ball (w:ℂ) (e i):=mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (by dsimp [e];positivity))
    obtain ⟨z,eq,zt,near,far⟩:=(exacts.and_eventually (inner.and (close.and (escape.eventually (eventually_gt_atTop (i:ℝ)))))).exists
    exact ⟨z,zt,eq,near,far⟩
  choose z zt level near far using ex
  let v(i:ℕ):=j.symm (d.symm (z i))
  have idj(i:ℕ):j (v i)=d.symm (z i):=j.apply_symm_apply _
  have idd(i:ℕ):d (j (v i))=z i:=by rw [idj,d.right_inv (zt i)]
  have idx(i:ℕ):X (v i)=(d.symm (z i):E3):=(jp _).symm.trans (congrArg Subtype.val (idj i))
  have ang:Tendsto (fun i=>d (j (v i))) atTop (𝓝 (w:ℂ)):=by
    simp only [idd]
    exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _=>dist_nonneg) (fun i=>(near i).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have inf:Tendsto (fun i=>‖X (v i)‖) atTop atTop:=by
    apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
    intro i
    rw [idx];exact (far i).le
  let Y:=fun i=>physicalDirectionGaussPair N (X (v i))
  have eq(i:ℕ):h (Y i)=t:=by simpa only [Y,idx,f] using level i
  have sp(i:ℕ):Y i∈(sphere (0:E3) 1) ×ˢ (sphere (0:E3) 1):=by
    have hp:0<‖(d.symm (z i):E3)‖:=(Nat.cast_nonneg i).trans_lt (far i)
    rw [show Y i=physicalDirectionGaussPair N (d.symm (z i)) by simp only [Y,idx]]
    constructor
    · apply mem_sphere_zero_iff_norm.mpr
      change ‖‖(d.symm (z i):E3)‖⁻¹ • (d.symm (z i):E3)‖=1
      rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,inv_mul_cancel₀ hp.ne']
    · exact mem_sphere_zero_iff_norm.mpr (normal.unit _ (d.symm (z i)).property)
  obtain ⟨y,_,k,inc,lim⟩:=((isCompact_sphere (0:E3) 1).prod (isCompact_sphere (0:E3) 1)).tendsto_subseq sp
  have inside(i:ℕ):j (v i)∈d.source:=idj i ▸ d.map_target (zt i)
  have mem:y∈idealJointSpatialGaussCluster d w N:=by
    apply (mem_joint_ideal_spatial_Gauss_cluster_iff_actual_escaping_samples s N j jp d rr target w cofinal y.1 y.2).mpr
    exact ⟨v ∘ k,.of_forall (fun i=>inside _),ang.comp inc.tendsto_atTop,inf.comp inc.tendsto_atTop,
      (continuous_fst.tendsto y).comp lim,(continuous_snd.tendsto y).comp lim⟩
  refine ⟨y,mem,tendsto_nhds_unique ((ch.tendsto y).comp lim) (tendsto_const_nhds.congr' (.of_forall (fun i=>(eq (k i)).symm))),v ∘ k,
    fun i=>⟨inside _,eq _⟩,ang.comp inc.tendsto_atTop,inf.comp inc.tendsto_atTop,lim⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.exact_physical_intermediate_level_with_one_genuine_joint_limit
