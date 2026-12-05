import TwoAxisHelicoid.PaperTheSingleCanonicalLogHeightOfAnActualInfiniteOriginalFixedPlaneSpiralIsAnalyticSolvesTheTrueMinimalGraphEquationAndRecoversItsCartesianSlopeFromTheMeasuredPhysicalNormalAtEveryInteriorParameter
import TwoAxisHelicoid.PaperAnActualSupportingCircleOnAnOriginalPlaneSectionForcesOneGenuineOneSidedExtremumOfThePhysicalAngularHeightOnEveryContinuousPolarSheetThroughTheContact
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology RealInnerProductSpace

theorem a_true_original_supporting_cylinder_at_an_interior_mark_of_an_infinite_polar_material_graph_forces_its_actual_canonical_angular_height_to_have_a_local_extremum_and_zero_angular_derivative
    (s:PaperSurface){m:E3}(un:‖m‖=1){B a:ℝ}(ap:0<a)
    (F:C(Ici (1:ℝ) × Icc (0:ℝ) B,s.carrier))(r:Ici (1:ℝ))(t:Icc (0:ℝ) B)
    (room:1<r.val)(phase:t.val∈Ioo 0 B):
    let X:=coordinateToEuclidean ∘ s.position
    let P:=concentrationPlaneProjection un
    let p:=X (F (r,t))
    let c:=inner ℝ p m
    let h:=originalInfiniteSpiralLogHeight s F a m
    let line:=fun y:ℝ=>(⟨Real.log r.val,2*Real.pi*t.val+y⟩:ℂ)
    (∀(u:Ici (1:ℝ))(v:Icc (0:ℝ) B),P (a • X (F (u,v)))=u.val • orientationRay (v.val:OrientationCircle)) →
    (∃δ>0,∀w∈s.image,inner ℝ w m=c → dist w p<δ → ‖p-c • m‖≤‖w-c • m‖) →
    IsLocalExtr (h ∘ line) 0 ∧ deriv (h ∘ line) 0=0 ∧
      (DifferentiableAt ℝ h (line 0) → fderiv ℝ h (line 0) Complex.I=0):=by
  classical
  intro X P p c h line proj witness
  obtain ⟨δ,dp,support⟩:=witness
  let b:=2*Real.pi
  have bp:0<b:=by dsimp [b];positivity
  let field:=fun z:ℝ×ℝ=>(Real.exp (Real.log r.val+z.1),(b*t.val+z.2)/b)
  have fc:Continuous field:=by dsimp [field];fun_prop
  let U:=field ⁻¹' (Ioi 1 ×ˢ Ioo 0 B)
  have op:IsOpen U:=(isOpen_Ioi.prod isOpen_Ioo).preimage fc
  have rpos:0<r.val:=zero_lt_one.trans room
  have zero:field (0,0)=(r.val,t.val):=by simp [field,Real.exp_log rpos,bp.ne']
  have start:(0,0)∈U:=by change field (0,0)∈Ioi (1:ℝ) ×ˢ Ioo (0:ℝ) B;rw [zero];exact ⟨room,phase⟩
  have mem(z:ℝ×ℝ)(hz:z∈U):1<(field z).1 ∧ (field z).2∈Ioo (0:ℝ) B:=hz
  let param(w:U):Ici (1:ℝ) × Icc (0:ℝ) B:=(⟨(field w.val).1,(mem _ w.property).1.le⟩,⟨(field w.val).2,(mem _ w.property).2.1.le,(mem _ w.property).2.2.le⟩)
  have pc:Continuous param:=((continuous_fst.comp (fc.comp continuous_subtype_val)).subtype_mk _).prodMk ((continuous_snd.comp (fc.comp continuous_subtype_val)).subtype_mk _)
  let V:=fun z:ℝ×ℝ=>if hz:z∈U then X (F (param ⟨z,hz⟩)) else p
  have ev(z:ℝ×ℝ)(hz:z∈U):V z=X (F (param ⟨z,hz⟩)):=dite_eq_left hz
  have vc:ContinuousOn V U:=by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact ((coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous).comp (F.continuous.comp pc)).congr (fun z=>(ev z.val z.property).symm)
  have v0:V (0,0)=p:=by
    rw [ev _ start];change X (F _)=X (F (r,t))
    congr 2
    exact Prod.ext (Subtype.ext (congrArg Prod.fst zero)) (Subtype.ext (congrArg Prod.snd zero))
  have length(x:E3):‖x-inner ℝ x m • m‖=‖P x‖:=by
    have split:concentrationPlaneInclusion un (P x)=x-inner ℝ x m • m:=by
      change (((normalReferencePlaneCoordinates un) ((normalReferencePlaneCoordinates un).symm ((normalReferencePlane m).orthogonalProjectionOnto x)):normalReferencePlane m):E3)=_
      rw [LinearIsometryEquiv.apply_symm_apply,normalReferencePlane_projection un,fixedNormalProjection_apply];rfl
    rw [←split,(concentrationPlaneProjection_properties un).2.2.2]
  have radius(u:Ici (1:ℝ))(v:Icc (0:ℝ) B):a*‖P (X (F (u,v)))‖=u.val:=by
    have e:=congrArg norm (proj u v)
    simpa only [map_smul,norm_smul,Real.norm_of_nonneg ap.le,Real.norm_of_nonneg (zero_le_one.trans u.property),orientationRay_norm,mul_one] using e
  have shorter(z:ℝ×ℝ)(hz:z∈U)(neg:z.1<0):‖V z-inner ℝ (V z) m • m‖<‖p-c • m‖:=by
    rw [length,show ‖p-c • m‖=‖P p‖ from length p,ev _ hz]
    apply lt_of_mul_lt_mul_left _ ap.le
    rw [radius,show a*‖P p‖=r.val from radius r t]
    change Real.exp (Real.log r.val+z.1)<r.val
    exact (Real.exp_lt_exp.mpr (show Real.log r.val+z.1<Real.log r.val by linarith only [neg])).trans_eq (Real.exp_log rpos)
  obtain ⟨_,_,_,ext,_⟩:=a_true_material_supporting_circle_forces_all_inner_points_of_each_small_polar_sheet_onto_one_height_side_and_an_actual_angular_extremum_on_its_contact_circle m c p rfl dp support V op start v0 vc (fun z hz=>⟨F (param ⟨z,hz⟩),(ev _ hz).symm⟩) shorter
  have near:∀ᶠ y:ℝ in 𝓝 0,(0,y)∈U:=(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (op.mem_nhds start)
  have eq(y:ℝ)(hy:(0,y)∈U):h (line y)=a*inner ℝ (V (0,y)) m:=by
    have room':1≤Real.exp (line y).re ∧ (line y).im/(2*Real.pi)∈Icc 0 B:=by
      exact ⟨(Real.exp_log rpos).symm ▸ r.property,(mem _ hy).2.1.le,(mem _ hy).2.2.le⟩
    change originalInfiniteSpiralLogHeight s F a m (line y)=_
    simp only [originalInfiniteSpiralLogHeight,dite_eq_left room']
    rw [ev _ hy,real_inner_smul_left]
    congr 4
    apply congrArg F
    apply Prod.ext
    · apply Subtype.ext;change Real.exp (Real.log r.val)=Real.exp (Real.log r.val+0);rw [add_zero]
    · rfl
  have critical:IsLocalExtr (h ∘ line) 0:=by
    rcases ext with mn|mx
    · left;filter_upwards [mn,near] with y ge hy;change h (line 0)≤h (line y);rw [eq 0 start,eq y hy];exact mul_le_mul_of_nonneg_left ge ap.le
    · right;filter_upwards [mx,near] with y le hy;change h (line y)≤h (line 0);rw [eq 0 start,eq y hy];exact mul_le_mul_of_nonneg_left le ap.le
  have der:deriv (h ∘ line) 0=0:=critical.elim IsLocalMin.deriv_eq_zero IsLocalMax.deriv_eq_zero
  refine ⟨critical,der,?_⟩
  intro diff
  have lin:HasDerivAt line Complex.I 0:=by
    have q:=((hasDerivAt_id (0:ℝ)).smul_const Complex.I).const_add (line 0)
    convert q using 1
    · ext y; simp [line,Complex.ext_iff]
    · simp
  exact ((diff.hasFDerivAt.comp_hasDerivAt 0 lin).deriv).symm.trans der
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_true_original_supporting_cylinder_at_an_interior_mark_of_an_infinite_polar_material_graph_forces_its_actual_canonical_angular_height_to_have_a_local_extremum_and_zero_angular_derivative
