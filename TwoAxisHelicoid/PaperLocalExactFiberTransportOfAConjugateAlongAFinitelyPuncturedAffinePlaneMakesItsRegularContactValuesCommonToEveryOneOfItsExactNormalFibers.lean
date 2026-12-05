import TwoAxisHelicoid.PaperUniformPositiveLeafProjectionChartsWithVanishingConjugateOscillationPropagateEveryPhysicalJointContactToEveryNeighboringExactVerticalFiber
import TwoAxisHelicoid.PaperFinitePunctureConnectivity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- Local uniform transport and connectedness of the punctured face propagate a finite physical joint contact all the way to every prescribed regular exact fiber. -/
theorem every_physical_joint_contact_label_on_a_finitely_punctured_affine_plane_with_local_transport_occurs_on_every_prescribed_regular_exact_normal_fiber
    {n:E3}(un:‖n‖=1)(Λ S:Set E3)(φ:E3→ℝ)(v c:ℝ):
    let P:=concentrationPlaneProjection un
    let H:=fun z:E3=>inner ℝ n z-c
    let C:=closure ((fun y:E3=>(y,φ y)) '' Λ)
    (S∩{w:E3|H w=0}).Finite →
    (∀w∉S,H w=0→(w,v)∈C→∃ρ>0,∀w':E3,H w'=0→dist (P w') (P w)<ρ→∃q:ℕ→E3,
       (∀i,q i∈Λ ∧ P (q i)=P w') ∧ Tendsto q atTop (𝓝 w') ∧ Tendsto (φ ∘ q) atTop (𝓝 v))→
    (∃w∉S,H w=0 ∧ (w,v)∈C)→∀w∉S,H w=0→∃q:ℕ→E3,
       (∀i,q i∈Λ ∧ P (q i)=P w) ∧ Tendsto q atTop (𝓝 w) ∧ Tendsto (φ ∘ q) atTop (𝓝 v):=by
  classical
  intro P H C finite transport starting
  let J:=fun u:ℂ=>concentrationPlaneInclusion un u+c • n
  have Jc:Continuous J:=(concentrationPlaneInclusion un).continuous.add continuous_const
  have JH(u:ℂ):H (J u)=0:=by
    have ort:inner ℝ (concentrationPlaneInclusion un u) n=0:=(normalReferencePlane_mem n _).mp ((normalReferencePlaneCoordinates un) u).property
    change inner ℝ n (concentrationPlaneInclusion un u+c • n)-c=0
    rw [inner_add_right,real_inner_comm (concentrationPlaneInclusion un u) n,ort,real_inner_smul_right,real_inner_self_eq_norm_sq,un]
    ring
  have PJ(u:ℂ):P (J u)=u:=by
    change concentrationPlaneProjection un (concentrationPlaneInclusion un u+c • n)=u
    rw [map_add,map_smul,(concentrationPlaneProjection_properties un).2.1,(concentrationPlaneProjection_properties un).1,smul_zero,add_zero]
  have back(w:E3)(hw:H w=0):J (P w)=w:=by
    have line:=the_distance_between_two_spatial_samples_is_at_most_their_orthogonal_projected_chord_plus_their_absolute_height_difference un (J (P w)) w
    have ex:inner ℝ n (J (P w))-inner ℝ n w=H (J (P w))-H w:=by dsimp only [H];ring
    rw [ex] at line
    change dist (J (P w)) w ≤ dist (P (J (P w))) (P w)+|H (J (P w))-H w| at line
    apply dist_le_zero.mp
    simpa only [PJ,dist_self,JH,hw,sub_zero,abs_zero,add_zero] using line
  let bad:=P '' (S∩{w:E3|H w=0})
  let A:=badᶜ
  have good(u:ℂ):u∈A ↔ J u∉S:=by
    constructor
    · intro inA js
      apply inA
      exact ⟨J u,⟨js,JH u⟩,PJ u⟩
    · rintro js ⟨w,⟨ws,hw⟩,rfl⟩
      exact js ((back _ hw).symm ▸ ws)
  have connected:IsConnected A:=(finite.image P).countable.isConnected_compl_of_one_lt_rank (by simp)
  let _ : ConnectedSpace A:=isConnected_iff_connectedSpace.mp connected
  let B:Set A:={u|(J u.val,v)∈C}
  have cl:IsClosed B:=(isClosed_closure.preimage ((Jc.comp continuous_subtype_val).prodMk continuous_const))
  have op:IsOpen B:=by
    rw [isOpen_iff_mem_nhds]
    intro b hb
    obtain ⟨ρ,rp,move⟩:=transport (J b.val) ((good _).mp b.property) (JH _) hb
    have U:{u:A|dist (u.val:ℂ) b.val<ρ}∈𝓝 b:=(continuous_subtype_val.continuousAt (ball_mem_nhds b.val rp))
    filter_upwards [U] with u hu
    have close:dist (P (J u.val)) (P (J b.val))<ρ:=by simpa only [PJ] using hu
    obtain ⟨q,qm,qc,qf⟩:=move (J u.val) (JH _) close
    apply mem_closure_of_tendsto (qc.prodMk_nhds qf)
    exact .of_forall fun i=>mem_image_of_mem _ (qm i).1
  obtain ⟨w,ws,wh,original⟩:=starting
  have bw:P w∈A:=(good _).mpr (by rwa [back _ wh])
  have first:(⟨P w,bw⟩:A)∈B:=by change (J (P w),v)∈C; rwa [back _ wh]
  have full:B=univ:=(show IsClopen B from ⟨cl,op⟩).eq_univ ⟨_,first⟩
  intro y reg height
  have py:P y∈A:=(good _).mpr (by rwa [back _ height])
  have by':(⟨P y,py⟩:A)∈B:=full ▸ mem_univ _
  have joint:(y,v)∈C:=by simpa only [B,mem_ofPred_eq,back _ height] using by'
  obtain ⟨ρ,rp,move⟩:=transport y reg height joint
  exact move y height (by simpa only [dist_self] using rp)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_physical_joint_contact_label_on_a_finitely_punctured_affine_plane_with_local_transport_occurs_on_every_prescribed_regular_exact_normal_fiber
