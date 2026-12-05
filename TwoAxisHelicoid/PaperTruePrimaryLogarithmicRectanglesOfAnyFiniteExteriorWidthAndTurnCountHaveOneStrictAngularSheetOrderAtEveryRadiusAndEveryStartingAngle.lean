import TwoAxisHelicoid.PaperEveryPrescribedNumberOfTurnsAndRadialDecadesOnALowPrimaryGapLeafLiftsJointlyOverTheWholeRectangleWithAnActualMarkedStartAndUniformSmallHeight
import TwoAxisHelicoid.PaperEveryConnectedFamilyOfLowCompleteAngularTurnsOnATruePrimaryGapLeafAroundANonzeroSingularityHasOneStrictHeightOrderOverAllStartingParameters
set_option maxHeartbeats 1300000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- The sheet separation has one strict sign simultaneously throughout
the complete rectangular logarithmic window of any prescribed size. -/
theorem each_low_primary_gap_leaf_over_a_whole_prescribed_exterior_rectangle_has_one_strict_order_between_every_two_consecutive_turns_at_every_radius_and_initial_angle
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a){w n:E3}
    (ws:w∈D.P)(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)(P:E3→L[ℝ]ℂ)(pn:∀v,‖P v‖≤‖v‖)
    (split:∀v,‖v‖≤‖P v‖+|inner ℝ v n|){c:ℝ}(cp:0<c)(gap:∀h∈Ioo (0:ℝ) c,¬IsFlatBlowdownPlane D.atlas n h)
    {W V:ℝ}(wp:0≤W)(vp:1≤V):
    ∃B>0,∃A≥(1:ℝ),∃d>0,∀y∈D.L\D.P,B<‖P y‖ → inner ℝ y n∈Ioo (0:ℝ) d →
    ∃F:C(Icc (0:ℝ) W×Icc (0:ℝ) V,E3),F (⟨0,le_rfl,wp⟩,⟨0,le_rfl,zero_le_one.trans vp⟩)=y ∧
      (∀z,F z∈D.atlas.leaf y ∧ P (F z)=(Real.exp z.1.val:ℂ)*orientationRay (z.2.val:OrientationCircle)*P y ∧ inner ℝ (F z) n≤A * inner ℝ y n) ∧
      ((∀(r:Icc (0:ℝ) W)(u v:Icc (0:ℝ) V),v.val=u.val+1 → inner ℝ (F (r,u)) n< inner ℝ (F (r,v)) n) ∨
       (∀(r:Icc (0:ℝ) W)(u v:Icc (0:ℝ) V),v.val=u.val+1 → inner ℝ (F (r,v)) n< inner ℝ (F (r,u)) n)) := by
  classical
  let T:=Icc (0:ℝ) W×Icc (0:ℝ) (V-1)
  let _ :PreconnectedSpace (Icc (0:ℝ) W):=isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let _ :PreconnectedSpace (Icc (0:ℝ) (V-1)):=isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  obtain ⟨ε,ep,force⟩:=all_once_traversed_turns_in_a_connected_family_on_an_actual_low_primary_leaf_have_the_same_strict_height_order_around_a_nonzero_central_singularity (T:=T)
  obtain ⟨R,rp,A,a1,δ,dp,make⟩:=every_large_primary_cylinder_admits_a_whole_prescribed_finite_angular_and_radial_rectangle_on_the_same_leaf_through_each_low_seed_with_uniform_height_control D flat normal P pn split cp gap wp (zero_le_one.trans vp)
  let r:=‖w‖/2
  have pr:0<r:=half_pos (norm_pos_iff.mpr nz)
  let B:=max R (r+‖P w‖)
  let d:=min δ (min c (ε*r)/A)
  have ap:0<A:=zero_lt_one.trans_le a1
  refine ⟨B,rp.trans_le (le_max_left _ _),A,a1,d,lt_min dp (div_pos (lt_min cp (mul_pos ep pr)) ap),?_⟩
  intro y yr far yh
  obtain ⟨F,start,all⟩:=make y yr ((le_max_left _ _).trans_lt far) ⟨yh.1,yh.2.trans_le (min_le_left _ _)⟩
  have low:A * inner ℝ y n< min c (ε*r):=by simpa only [mul_comm A] using (lt_div_iff₀ ap).mp (yh.2.trans_le (min_le_right δ (min c (ε*r)/A)))
  have positive:∀v∈D.atlas.leaf y,0< inner ℝ v n:=(a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside flat yr yh.1.ne').resolve_right (fun bad=>yh.1.asymm (bad y (D.atlas.mem_leaf_self _)))
  let shift(t:unitInterval)(z:T):Icc (0:ℝ) V:=⟨z.2.val+t.val,add_nonneg z.2.property.1 t.property.1,by linarith only [z.2.property.2,t.property.2]⟩
  let track:=fun u:unitInterval×T=>(u.2.1,shift u.1 u.2)
  have ct:Continuous track:= (continuous_fst.comp continuous_snd).prodMk (Continuous.subtype_mk ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).add (continuous_subtype_val.comp continuous_fst)) _)
  let G:C(unitInterval×T,E3):=⟨fun u=>F (track u),F.continuous.comp ct⟩
  have metric(z:T):‖P y‖≤‖P (G (0,z))‖:=by
    change ‖P y‖≤‖P (F (track (0,z)))‖
    rw [(all (track (0,z))).2.1,norm_mul,norm_mul,orientationRay_norm,mul_one,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (Real.one_le_exp_iff.mpr z.1.property.1) (norm_nonneg (P y))
  have before(t:unitInterval)(z:T):inner ℝ (G (t,z)) n< min c (ε*r):=(all _).2.2.trans_lt low
  have pos(z:T):0< inner ℝ (G (0,z)) n:=positive _ (all _).1
  have rot(a b:ℝ):orientationRay ((a+b:ℝ):OrientationCircle)=orientationRay (a:OrientationCircle)*orientationRay (b:OrientationCircle):=by
    simp only [orientationRay,orientationCircleHomeomorph,AddCircle.homeomorphCircle_apply,AddCircle.coe_add,AddCircle.toCircle_add,Circle.coe_mul]
  have path(t:unitInterval)(z:T):P (G (t,z))=orientationRay (t.val:OrientationCircle)*P (G (0,z)):=by
    change P (F (track (t,z)))=_*P (F (track (0,z)))
    rw [(all _).2.1,(all _).2.1]
    change _*orientationRay ((z.2.val+t.val:ℝ):OrientationCircle)*P y=_*(_*orientationRay ((z.2.val+(0:unitInterval).val:ℝ):OrientationCircle)*P y)
    change _*orientationRay ((z.2.val+t.val:ℝ):OrientationCircle)*P y=_*(_*orientationRay ((z.2.val+0:ℝ):OrientationCircle)*P y)
    rw [add_zero,rot];ring
  have order:=force D ws nz wh flat P pn split r pr le_rfl yr G (fun z=>((le_max_right _ _).trans_lt far).trans_le (metric z)) pos (fun z=>gap _ ⟨pos z,(before 0 z).trans_le (min_le_left _ _)⟩) (fun t z=>⟨(all _).1,path t z,(before t z).trans_le (min_le_right _ _)⟩)
  refine ⟨F,start,all,?_⟩
  have ends (a:Icc (0:ℝ) W)(u v:Icc (0:ℝ) V)(plus:v.val=u.val+1):
      ∃z:T,G (0,z)=F (a,u) ∧ G (1,z)=F (a,v):=by
    let z:T:=(a,⟨u.val,u.property.1,by linarith only [v.property.2,plus]⟩)
    refine ⟨z,congrArg F (Prod.ext rfl (Subtype.ext (add_zero _))),congrArg F (Prod.ext rfl (Subtype.ext plus.symm))⟩
  rcases order with forward|backward
  · left
    intro a u v plus
    obtain ⟨z,eq,eq'⟩:=ends a u v plus
    simpa only [eq,eq'] using forward z
  · right
    intro a u v plus
    obtain ⟨z,eq,eq'⟩:=ends a u v plus
    simpa only [eq,eq'] using backward z
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_low_primary_gap_leaf_over_a_whole_prescribed_exterior_rectangle_has_one_strict_order_between_every_two_consecutive_turns_at_every_radius_and_initial_angle
