import TwoAxisHelicoid.PaperUnorientedFlatnessInAnOriginalBallYieldsAnActualSmallHeightProjectionDisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- If a material patch over the normal plane is uniformly flat on a
large enough physical ball, it contains an actual point on the normal
axis with controlled change of its physical axial height. -/
theorem a_flat_original_ball_reaches_its_normal_axis_with_controlled_change_of_true_height
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    (p:s.carrier){m:E3}(mu:‖m‖=1){r:ℝ}(rp:0<r):
    let X:=coordinateToEuclidean ∘ s.position
    ‖fixedNormalProjection m (X p)‖<r →
    (∀q:s.carrier,dist (X q) (X p)<4*r → ‖N (X q)-m‖<1/4 ∨ ‖N (X q)+m‖<1/4) →
    ∃q:s.carrier,fixedNormalProjection m (X q)=0 ∧ |inner ℝ m (X q-X p)|≤‖fixedNormalProjection m (X p)‖:=by
  intro X innerBall cone
  obtain ⟨nc,unit,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  let u:= -(fixedNormalProjection m (X p))
  have small:u∈ball (0:E3) r:=mem_ball_zero_iff.mpr (by simpa only [u,norm_neg] using innerBall)
  have perp:inner ℝ u m=0:=by
    simp only [u,inner_neg_left,fixedNormalProjection_apply,projectedTangentVelocity,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,mu,one_pow,mul_one,sub_self,neg_zero]
  have center:=cone p (by rw [dist_self];linarith)
  have get:∃F:E3→s.carrier,∀v∈ball (0:E3) r,inner ℝ v m=0 →
      fixedNormalProjection m (X (F v)-X p)=v ∧ |inner ℝ m (X (F v)-X p)|≤4*(1/4)*‖v‖:=by
    rcases center with near|near
    · obtain ⟨F,_,_,all⟩:=a_physical_ball_with_small_unoriented_tilt_carries_a_genuine_projection_disk_at_its_mark s (N ∘ X) nc unit orth p mu rp (η:=1/4) le_rfl near cone
      exact ⟨F,all⟩
    · let n:=fun q:s.carrier=> -(N (X q))
      have c:Continuous n:=nc.neg
      have one(q:s.carrier):‖n q‖=1:=by simpa only [n,norm_neg] using unit q
      have o(q:s.carrier)(v:ℂ):inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (n q)=0:=by
        rw [show n q= -(N (X q)) from rfl,inner_neg_right,show inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N (X q))=0 from orth q v,neg_zero]
      have zn(q:s.carrier):‖n q-m‖=‖N (X q)+m‖:=by
        rw [show n q-m= -(N (X q)+m) by dsimp only [n];abel,norm_neg]
      have zp(q:s.carrier):‖n q+m‖=‖N (X q)-m‖:=by
        rw [show n q+m= -(N (X q)-m) by dsimp only [n];abel,norm_neg]
      obtain ⟨F,_,_,all⟩:=a_physical_ball_with_small_unoriented_tilt_carries_a_genuine_projection_disk_at_its_mark s n c one o p mu rp (η:=1/4) le_rfl (by rwa [zn]) (fun q hq=>by rw [zn,zp];exact (cone q hq).symm)
      exact ⟨F,all⟩
  obtain ⟨F,law⟩:=get
  obtain ⟨pr,height⟩:=law u small perp
  rw [map_sub] at pr
  refine ⟨F u,?_,?_⟩
  · dsimp only [u] at pr
    exact sub_left_inj.mp ((show fixedNormalProjection m (X (F u))-fixedNormalProjection m (X p)=0-fixedNormalProjection m (X p) by simpa only [zero_sub] using pr))
  · simpa only [u,norm_neg,show (4:ℝ)*(1/4)=1 by norm_num,one_mul] using height
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_flat_original_ball_reaches_its_normal_axis_with_controlled_change_of_true_height
