import TwoAxisHelicoid.PaperOpenQuadraticAngularWindowsAboveLinearLogarithmicThresholdsCoverAWholeParabolicHornAndTheirCompatibleContinuousSectionsGlueThere
import TwoAxisHelicoid.PaperShallowActualPrimaryRadialFamiliesAdmitJointAngularLiftsOfQuadraticLogWidthWithHeightControlledByTheFiveEighthsPowerOfThePhysicalRadius
set_option maxHeartbeats 1200000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff

theorem every_genuine_square_root_shallow_radial_ray_on_a_nonflat_primary_leaf_extends_on_one_whole_open_two_sided_quadratic_angular_horn_with_unique_physical_vertical_continuations
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    let h:=fun q:E3=>inner ℝ q n
    ∃L≥(1:ℝ),∃B>0,∃d>0,∀x∈D.L\D.P,¬IsFlatBlowdownPlane D.atlas n (h x) →
      ∀{R ε:ℝ},B<R → ε∈Ioo (0:ℝ) d → ∀p:C(ℝ,E3),
      (∀u:ℝ,0<u → p u∈D.atlas.leaf x ∧ P (p u)=(Real.exp u:ℂ)*(R:ℂ) ∧ h (p u)∈Ioc (0:ℝ) (ε*R*Real.exp (u/2))) →
      ∃F:ℂ→E3,ContinuousOn F (primaryQuadraticAngularHorn L) ∧
      ∀z∈primaryQuadraticAngularHorn L,F z∈D.atlas.leaf x ∧ P (F z)=Complex.exp z*(R:ℂ) ∧
        h (F z)∈Ioc (0:ℝ) (ε*R*Real.exp (5*z.re/8)) ∧
        ∀g:C(unitInterval,E3),g 0=p z.re →
          (∀t,g t∈D.atlas.leaf x ∧ P (g t)=Complex.exp (⟨z.re,t.val*z.im⟩:ℂ)*(R:ℂ)) → g 1=F z:=by
  intro P h
  have pn:∀v,‖P v‖≤‖v‖:=(concentrationPlaneProjection_properties flat.1).2.2.1
  have dec:=(the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map flat.1 (Or.inl (rfl:(1:ℝ)=1))).1
  have split(v:E3):‖v‖≤‖P v‖+|inner ℝ v n|:=by
    calc ‖v‖=‖concentrationPlaneInclusion flat.1 (P v)+inner ℝ v n • n‖:=congrArg norm (dec v).symm
         _≤_ := (norm_add_le _ _).trans_eq (by rw [(concentrationPlaneProjection_properties flat.1).2.2.2,norm_smul,flat.1,mul_one,Real.norm_eq_abs])
  obtain ⟨L,lp,S,sp,δ,δp,build⟩:=every_true_square_root_height_radial_family_on_one_nonflat_primary_leaf_has_joint_lifts_over_quadratic_angular_windows_with_five_eighths_height_growth D flat normal
  obtain ⟨B,bp,κ,κp,uniq⟩:=two_connected_continuous_spatial_lifts_on_one_nonflat_actual_primary_leaf_with_the_same_projection_and_one_common_mark_agree_if_one_lies_in_the_fixed_shallow_exterior_cone (T:=unitInterval) D flat normal P split
  refine ⟨L,lp,max S B,sp.trans_le (le_max_left _ _),min δ κ,lt_min δp κp,?_⟩
  intro x xr nf R ε big low p marks
  have rp:0<R:=sp.trans ((le_max_left _ _).trans_lt big)
  have ep:=low.1
  let U:=primaryAngularWindow L
  have make(j:ℕ):∃F:C(U j,E3),(∀t:U j,t.val.im=0 → F t=p t.val.re) ∧
      ∀t:U j,F t∈D.atlas.leaf x ∧ P (F t)=Complex.exp t.val*(R:ℂ) ∧
        h (F t)∈Ioc (0:ℝ) (ε*R*Real.exp (5*t.val.re/8)):=by
    let u:C(U j,ℝ):=⟨fun t=>t.val.re,Complex.continuous_re.comp continuous_subtype_val⟩
    let θ:C(U j,ℝ):=⟨fun t=>t.val.im,Complex.continuous_im.comp continuous_subtype_val⟩
    obtain ⟨F,center,all⟩:=build x xr nf ((le_max_left _ _).trans_lt big) ⟨ep,low.2.trans_le (min_le_left _ _)⟩ (j+1) (Nat.succ_pos _) (p.comp u) u θ (by
      intro t
      obtain ⟨zx,zy⟩:=t.property
      have pos:0<u t:=(mul_pos (zero_lt_one.trans_le lp) (by positivity : 0<((j+1:ℕ):ℝ))).trans zx
      obtain ⟨mem,pr,hb⟩:=marks _ pos
      refine ⟨mem,zx.le,zy.le,?_,hb⟩
      change ‖P (p (u t))‖=_
      rw [pr,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg rp.le,Real.norm_of_nonneg (Real.exp_pos _).le,mul_comm])
    refine ⟨F,center,?_⟩
    intro t
    obtain ⟨zx,_⟩:=t.property
    have pos:0<t.val.re:=(mul_pos (zero_lt_one.trans_le lp) (by positivity : 0<((j+1:ℕ):ℝ))).trans zx
    obtain ⟨mem,proj,bnd⟩:=all t
    refine ⟨mem,?_,bnd⟩
    rw [proj]
    change Complex.exp ((t.val.im:ℂ)*I)*P (p t.val.re)=_
    rw [(marks _ pos).2.1,Complex.ofReal_exp,←mul_assoc,←Complex.exp_add,add_comm,Complex.re_add_im]
  choose f start info using make
  let atAngle(z:ℂ)(t:unitInterval):ℂ:=⟨z.re,t.val*z.im⟩
  have pathC(z:ℂ):Continuous (atAngle z):=by
    rw [show atAngle z=(fun t:unitInterval=>(z.re:ℂ)+((t.val*z.im:ℝ):ℂ)*I) by funext t;apply Complex.ext <;> simp [atAngle]]
    fun_prop
  have compat(j:ℕ){z:ℂ}(hz:z∈U j):∀g:C(unitInterval,E3),g 0=p z.re →
    (∀t,g t∈D.atlas.leaf x ∧ P (g t)=Complex.exp (atAngle z t)*(R:ℂ)) → g 1=f j ⟨z,hz⟩:=by
    intro g g0 trace
    have inU(t:unitInterval):atAngle z t∈U j:=by
      refine ⟨hz.1,lt_of_le_of_lt ?_ hz.2⟩
      change |t.val*z.im|≤|z.im|
      rw [abs_mul,abs_of_nonneg t.property.1]
      exact mul_le_of_le_one_left (abs_nonneg _) t.property.2
    let traj:unitInterval→U j:=fun t=>⟨atAngle z t,inU t⟩
    have ct:Continuous traj:=Continuous.subtype_mk (pathC z) _
    let G:C(unitInterval,E3):=(f j).comp ⟨traj,ct⟩
    have ginit:G 0=g 0:=(start j (traj 0) (by simp [traj,atAngle])).trans g0.symm
    have cr(t:unitInterval):B<‖G t‖ ∧ |h (G t)|<κ*‖G t‖:=by
      have zx:0<z.re:=(mul_pos (zero_lt_one.trans_le lp) (by positivity : 0<((j+1:ℕ):ℝ))).trans hz.1
      obtain ⟨_,proj,ps,ht⟩:=info j (traj t)
      have nr:‖P (G t)‖=R*Real.exp z.re:=by change ‖P (f j (traj t))‖=_;rw [proj,norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_of_nonneg rp.le,mul_comm]
      have wide:R*Real.exp z.re≤‖G t‖:=nr ▸ pn _
      refine ⟨((le_max_right _ _).trans_lt big).trans_le ((le_mul_of_one_le_right rp.le (Real.one_le_exp zx.le)).trans wide),?_⟩
      rw [abs_of_pos (show 0<h (G t) from ps)]
      apply lt_of_le_of_lt ht
      change ε*R*Real.exp (5*z.re/8)<κ*‖G t‖
      calc
        _ ≤ ε*(R*Real.exp z.re):=by rw [←mul_assoc];exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (mul_nonneg ep.le rp.le)
        _ < κ*(R*Real.exp z.re):=mul_lt_mul_of_pos_right (low.2.trans_le (min_le_right _ _)) (mul_pos rp (Real.exp_pos _))
        _ ≤ _:=mul_le_mul_of_nonneg_left wide κp.le
    have eq:=uniq x xr nf G g (fun t=>(info j (traj t)).1) (fun t=>(trace t).1) cr (fun t=>(info j (traj t)).2.1.trans (trace t).2.symm) 0 ginit 1
    have endt:traj 1=⟨z,hz⟩:=Subtype.ext (Complex.ext rfl (one_mul _))
    change f j (traj 1)=g 1 at eq
    rwa [endt,eq_comm] at eq
  have same(i j:ℕ)(z:ℂ)(hi:z∈U i)(hj:z∈U j):f i ⟨z,hi⟩=f j ⟨z,hj⟩:=by
    let lift(t:unitInterval):U i:=⟨atAngle z t,hi.1,by
      change |t.val*z.im|<_
      rw [abs_mul,abs_of_nonneg t.property.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) t.property.2).trans_lt hi.2⟩
    have ct:Continuous lift:=Continuous.subtype_mk (pathC z) _
    let g:C(unitInterval,E3):=(f i).comp ⟨lift,ct⟩
    have eq:=compat j hj g (start i (lift 0) (by simp [lift,atAngle])) (fun t=>⟨(info i (lift t)).1,(info i (lift t)).2.1⟩)
    change f i (lift 1)=_ at eq
    rwa [show lift 1=⟨z,hi⟩ from Subtype.ext (Complex.ext rfl (one_mul _))] at eq
  obtain ⟨F,cont,atF⟩:=compatible_continuous_sections_on_quadratic_angular_windows_starting_at_linear_logarithmic_thresholds_glue_over_one_whole_quadratic_horn (zero_lt_one.trans_le lp) x f same
  refine ⟨F,cont,?_⟩
  intro z hz
  obtain ⟨j,hj⟩:=quadratic_angular_horn_is_covered_by_linear_starting_windows (zero_lt_one.trans_le lp) hz
  rw [atF j z hj]
  exact ⟨(info j _).1,(info j _).2.1,(info j _).2.2,compat j hj⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_genuine_square_root_shallow_radial_ray_on_a_nonflat_primary_leaf_extends_on_one_whole_open_two_sided_quadratic_angular_horn_with_unique_physical_vertical_continuations
