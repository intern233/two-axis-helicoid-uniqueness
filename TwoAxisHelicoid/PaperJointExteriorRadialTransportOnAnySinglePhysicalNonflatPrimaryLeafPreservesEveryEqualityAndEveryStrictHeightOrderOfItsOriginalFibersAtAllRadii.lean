import TwoAxisHelicoid.PaperEveryContinuousFamilyOfSufficientlyShallowExteriorSeedsOnOneActualNonflatPrimaryLeafFlowsJointlyAlongAllOutwardRaysWithRelativeSquareRootHeightControl
set_option maxHeartbeats 1300000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
theorem one_joint_outward_radial_transport_of_any_continuous_low_family_on_a_nonflat_primary_leaf_preserves_all_fiber_equalities_and_strict_vertical_orders_simultaneously_at_all_exterior_radii_uniformly_in_the_parameter_space
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    let h:=fun q:E3=>inner ℝ q n
    ∃C:ℝ,0<C ∧ ∃B>0,∃d>0,∀x∈D.L\D.P,¬IsFlatBlowdownPlane D.atlas n (h x) →
      ∀{T:Type*}[TopologicalSpace T],∀p:C(T,E3),(∀v,p v∈D.atlas.leaf x ∧ B<‖P (p v)‖ ∧ h (p v)∈Ioo (0:ℝ) (d*‖P (p v)‖)) →
      ∃F:C(Ici (0:ℝ)×T,E3),(∀v,F (⟨(0:ℝ),show (0:ℝ)≤0 from le_rfl⟩,v)=p v) ∧
        (∀u v,F (u,v)∈D.atlas.leaf x ∧ P (F (u,v))=(Real.exp u.val:ℂ)*P (p v) ∧
          h (F (u,v))∈Ioc (0:ℝ) (C*Real.exp (u.val/2)*h (p v))) ∧
        ∀v w,P (p v)=P (p w) → ∀u,(F (u,v)=F (u,w) ↔ p v=p w) ∧
          (h (F (u,v))<h (F (u,w)) ↔ h (p v)<h (p w)) := by
  intro P h
  let half:=Ici (0:ℝ)
  let _ :PreconnectedSpace half:=isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ici
  let zero:half:=⟨0,show (0:ℝ)≤0 from le_rfl⟩
  have dec:=(the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map flat.1 (Or.inl (rfl:(1:ℝ)=1))).1
  have split(v:E3):‖v‖≤‖P v‖+|inner ℝ v n|:=by
    calc ‖v‖=‖concentrationPlaneInclusion flat.1 (P v)+inner ℝ v n • n‖:=congrArg norm (dec v).symm
         _≤_ := (norm_add_le _ _).trans_eq (by rw [(concentrationPlaneProjection_properties flat.1).2.2.2,norm_smul,flat.1,mul_one,Real.norm_eq_abs])
  have pn:∀v,‖P v‖≤‖v‖:=(concentrationPlaneProjection_properties flat.1).2.2.1
  obtain ⟨C,cp,R,_,d,dp,draw⟩:=every_continuous_family_of_shallow_exterior_points_on_one_nonflat_primary_leaf_has_one_joint_continuous_outward_radial_lift_at_all_radii_with_square_root_height_control_with_constants_independent_of_parameter_space D flat normal
  obtain ⟨S,sp,κ,κp,agree⟩:=two_connected_continuous_spatial_lifts_on_one_nonflat_actual_primary_leaf_with_the_same_projection_and_one_common_mark_agree_if_one_lies_in_the_fixed_shallow_exterior_cone (T:=half) D flat normal P split
  refine ⟨C,cp,max R S,sp.trans_le (le_max_right _ _),min d (κ/C),lt_min dp (div_pos κp cp),?_⟩
  intro x xr nf T _ p marks
  obtain ⟨F,initial,fields⟩:=draw x xr nf p (fun v=>⟨(marks v).1,(le_max_left _ _).trans_lt (marks v).2.1,(marks v).2.2.1,(marks v).2.2.2.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))⟩)
  refine ⟨F,initial,fields,?_⟩
  let f(v:T):C(half,E3):=⟨fun u=>F (u,v),F.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have cone(v:T)(u:half):S<‖f v u‖ ∧ |h (f v u)|<κ*‖f v u‖:=by
    have nr:‖P (f v u)‖=Real.exp u.val*‖P (p v)‖:=by
      rw [show P (f v u)=_ from (fields u v).2.1,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    have lower:‖P (p v)‖≤‖f v u‖:=by
      apply le_trans _ (pn _)
      rw [nr];exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp_iff.mpr u.property)
    have small:C*h (p v)<κ*‖P (p v)‖:=by
      have init:=(marks v).2.2.2.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg (P (p v))))
      rw [show (κ/C)*‖P (p v)‖=κ*‖P (p v)‖/C by ring] at init
      simpa only [mul_comm C] using (lt_div_iff₀ cp).mp init
    refine ⟨((le_max_right _ _).trans_lt (marks v).2.1).trans_le lower,?_⟩
    rw [abs_of_pos (show 0<h (f v u) from (fields u v).2.2.1)]
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (pn _) κp.le)
    rw [nr]
    calc h (f v u) ≤ _ :=(fields u v).2.2.2
         _ ≤ C*Real.exp u.val*h (p v) :=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (half_le_self u.property)) cp.le) (marks v).2.2.1.le
         _ = (C*h (p v))*Real.exp u.val :=by ring
         _ < (κ*‖P (p v)‖)*Real.exp u.val :=mul_lt_mul_of_pos_right small (Real.exp_pos _)
         _ = _ :=by ring
  intro v w same u
  have fiber(t:half):P (f v t)=P (f w t):=by
    change P (F (t,v))=P (F (t,w))
    rw [(fields t v).2.1,(fields t w).2.1,same]
  have unique(a b:half)(equal:f v a=f w a):f v b=f w b:=agree x xr nf (f v) (f w) (fun t=>(fields t v).1) (fun t=>(fields t w).1) (cone v) fiber a equal b
  have fl(t:half)(e:h (f v t)=h (f w t)):f v t=f w t:=by
    calc f v t=concentrationPlaneInclusion flat.1 (P (f v t))+h (f v t) • n:=(dec _).symm
         _=_:=by rw [fiber,e];exact dec _
  have hv:Continuous (fun t:half=>h (f v t)):=(f v).continuous.inner continuous_const
  have hw:Continuous (fun t:half=>h (f w t)):=(f w).continuous.inner continuous_const
  have strict(a b:half)(lt:h (f v a)<h (f w a)):h (f v b)<h (f w b):=by
    by_contra! ge
    obtain ⟨t,eq⟩:=intermediate_value_univ₂ hv hw lt.le ge
    exact lt.ne (congrArg h (unique t a (fl t eq)))
  have at0(v:T):f v zero=p v:=initial v
  exact ⟨⟨fun e=>(at0 v).symm.trans ((unique u zero e).trans (at0 w)),fun e=>unique zero u ((at0 v).trans (e.trans (at0 w).symm))⟩,by
    change h (f v u)<h (f w u) ↔ _
    rw [←at0 v,←at0 w]
    exact ⟨strict u zero,strict zero u⟩⟩
theorem one_joint_outward_radial_transport_of_any_continuous_low_family_on_a_nonflat_primary_leaf_preserves_all_fiber_equalities_and_strict_vertical_orders_simultaneously_at_all_exterior_radii
    {T:Type*}[TopologicalSpace T]{s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    let h:=fun q:E3=>inner ℝ q n
    ∃C:ℝ,0<C ∧ ∃B>0,∃d>0,∀x∈D.L\D.P,¬IsFlatBlowdownPlane D.atlas n (h x) →
      ∀p:C(T,E3),(∀v,p v∈D.atlas.leaf x ∧ B<‖P (p v)‖ ∧ h (p v)∈Ioo (0:ℝ) (d*‖P (p v)‖)) →
      ∃F:C(Ici (0:ℝ)×T,E3),(∀v,F (⟨(0:ℝ),show (0:ℝ)≤0 from le_rfl⟩,v)=p v) ∧
        (∀u v,F (u,v)∈D.atlas.leaf x ∧ P (F (u,v))=(Real.exp u.val:ℂ)*P (p v) ∧
          h (F (u,v))∈Ioc (0:ℝ) (C*Real.exp (u.val/2)*h (p v))) ∧
        ∀v w,P (p v)=P (p w) → ∀u,(F (u,v)=F (u,w) ↔ p v=p w) ∧
          (h (F (u,v))<h (F (u,w)) ↔ h (p v)<h (p w)) := by
  obtain ⟨C,cp,B,bp,d,dp,all⟩:=one_joint_outward_radial_transport_of_any_continuous_low_family_on_a_nonflat_primary_leaf_preserves_all_fiber_equalities_and_strict_vertical_orders_simultaneously_at_all_exterior_radii_uniformly_in_the_parameter_space D flat normal
  exact ⟨C,cp,B,bp,d,dp,fun x xr nf p=>all x xr nf p⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_joint_outward_radial_transport_of_any_continuous_low_family_on_a_nonflat_primary_leaf_preserves_all_fiber_equalities_and_strict_vertical_orders_simultaneously_at_all_exterior_radii
#print axioms TwoAxisHelicoid.Paper.one_joint_outward_radial_transport_of_any_continuous_low_family_on_a_nonflat_primary_leaf_preserves_all_fiber_equalities_and_strict_vertical_orders_simultaneously_at_all_exterior_radii_uniformly_in_the_parameter_space
