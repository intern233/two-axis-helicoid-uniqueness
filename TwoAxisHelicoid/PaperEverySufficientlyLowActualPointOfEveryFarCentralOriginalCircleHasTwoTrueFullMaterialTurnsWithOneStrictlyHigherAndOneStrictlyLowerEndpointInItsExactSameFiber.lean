import TwoAxisHelicoid.PaperEveryFarOriginalMaterialMarkInOneFixedCentralPolarWindowLiesAtItsExactPrescribedParameterOnAGenuineEmbeddedOrderedSpiralInTheSamePhysicalPlane
import TwoAxisHelicoid.PaperAtEveryFixedFarPhysicalEquatorialAnnulusOfAnOriginalUnmarkedMinimalTorusAllDistinctMaterialSheetsHaveACommonPositiveTrueHeightSeparationAcrossAllItsFibers
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology RealInnerProductSpace

/-- One genuine traversal of the physical unit-radius projected circle, in
either angular orientation. Its initial and final points are actual material. -/
def IsOriginalCentralMaterialUnitTurn (s:PaperSurface){m:E3}(mu:‖m‖=1)(a ε:ℝ)(θ:OrientationCircle)(u v:s.carrier):Prop:=
  let X:=coordinateToEuclidean ∘ s.position
  ∃sign:ℝ,(sign=1 ∨ sign= -1) ∧ ∃γ:C(unitInterval,s.carrier),γ 0=u ∧ γ 1=v ∧
    ∀t:unitInterval,concentrationPlaneProjection mu (a • X (γ t))=orientationRay (θ+((sign*t.val:ℝ):OrientationCircle)) ∧
      |inner ℝ (a • X (γ t)) m|<ε

theorem at_every_sufficiently_far_original_unit_circle_each_low_true_fiber_seed_has_one_strictly_upward_and_one_strictly_downward_full_physical_material_turn_inside_a_prescribed_height_band
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){m:E3}(mu:‖m‖=1)
    (fixed:originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) m)
    {ε:ℝ}(ep:0<ε):
    let X:=coordinateToEuclidean ∘ s.position
    let P:=concentrationPlaneProjection mu
    ∃d>0,∃δ>0,∀a∈Ioo (0:ℝ) δ,∀θ:OrientationCircle,∀p:s.carrier,
    let H:=fun q:s.carrier=>inner ℝ (a • X q) m
    |H p|<d → P (a • X p)=orientationRay θ →
      ∃lo hi:s.carrier,H lo<H p ∧ H p<H hi ∧ IsOriginalCentralMaterialUnitTurn s mu a ε θ p lo ∧ IsOriginalCentralMaterialUnitTurn s mu a ε θ p hi:=by
  intro X P
  obtain ⟨d,dp,δ,δp,go⟩:=every_sufficiently_low_original_material_mark_over_a_far_fixed_polar_rectangle_lies_at_its_prescribed_parameter_of_a_strictly_ordered_embedded_spiral s normal mu fixed (lo:=1) (hi:=1) (B:=4) zero_lt_one ⟨le_rfl,le_rfl⟩ (by norm_num) ep
  refine ⟨d,dp,δ,δp,?_⟩
  intro a ab θ p H low foot
  let t₀:=AddCircle.equivIco (1:ℝ) 1 θ
  have raw:t₀.val∈Ico (1:ℝ) 2:=⟨t₀.property.1,by linarith only [show t₀.val<1+1 from t₀.property.2]⟩
  have coe:((t₀.val:ℝ):OrientationCircle)=θ:=AddCircle.coe_equivIco
  let D:=Icc (1:ℝ) 1 ×ˢ Icc (0:ℝ) 4
  let v:D:=⟨(1,t₀.val),⟨⟨le_rfl,le_rfl⟩,by constructor <;> linarith only [raw.1,raw.2]⟩⟩
  obtain ⟨k,_,G,mark,emb,geo,order,_⟩:=go a ab v p low (by change P (a • X p)=(1:ℝ) • orientationRay ((t₀.val:ℝ):OrientationCircle);rwa [one_smul,coe])
  have cG:ContinuousOn G D:=continuousOn_iff_continuous_domRestrict.mpr emb.continuous
  let q:=fun sign:ℝ=>G (1,t₀.val+sign)
  have arc(sign:ℝ)(sg:sign=1 ∨ sign= -1):IsOriginalCentralMaterialUnitTurn s mu a ε θ p (q sign):=by
    let key:unitInterval→ℝ×ℝ:=fun t=>(1,t₀.val+sign*t.val)
    have mem(t:unitInterval):key t∈D:=by
      refine ⟨⟨le_rfl,le_rfl⟩,?_⟩
      change t₀.val+sign*t.val∈Icc (0:ℝ) 4
      rcases sg with eq|eq <;> rw [eq] <;> constructor <;> linarith only [raw.1,raw.2,t.property.1,t.property.2]
    have ck:Continuous key:=continuous_const.prodMk (continuous_const.add (continuous_const.mul continuous_subtype_val))
    let γ:C(unitInterval,s.carrier):=⟨fun t=>G (key t),cG.comp_continuous ck mem⟩
    refine ⟨sign,sg,γ,?_,?_,?_⟩
    · change G (1,t₀.val+sign*(0:ℝ))=p;rw [mul_zero,add_zero];exact mark
    · change G (1,t₀.val+sign*(1:ℝ))=G (1,t₀.val+sign);rw [mul_one]
    · intro t
      obtain ⟨ht,_,pos⟩:=geo (key t) (mem t)
      refine ⟨?_,ht.trans_le (min_le_right _ _)⟩
      change P (a • X (G (key t)))=_
      change a • X (G (key t))=concentrationPlaneInclusion mu ((1:ℝ) • orientationRay ((t₀.val+sign*t.val:ℝ):OrientationCircle))+H (G (key t)) • m at pos
      rw [pos,one_smul,map_add,map_smul,show P m=0 from (concentrationPlaneProjection_properties mu).2.1,smul_zero,add_zero,(concentrationPlaneProjection_properties mu).1,AddCircle.coe_add,coe]
  have p0:G (1,t₀.val)=p:=mark
  have iz(x:ℝ)(xh:x=t₀.val ∨ x=t₀.val-1):(1,x)∈Icc (1:ℝ) 1 ×ˢ Icc (0:ℝ) (4-1):=by
    refine ⟨⟨le_rfl,le_rfl⟩,?_⟩;rcases xh with eq|eq <;> rw [eq] <;> constructor <;> linarith only [raw.1,raw.2]
  have center:t₀.val-1+1=t₀.val:=by ring
  rcases order with up|down
  · have left:=up (1,t₀.val-1) (iz _ (Or.inr rfl))
    have right:=up (1,t₀.val) (iz _ (Or.inl rfl))
    change H (G (1,t₀.val-1))<H (G (1,t₀.val-1+1)) at left
    change H (G (1,t₀.val))<H (q 1) at right
    rw [center,p0] at left;rw [p0] at right
    exact ⟨q (-1),q 1,by simpa [q,sub_eq_add_neg] using left,right,arc _ (Or.inr rfl),arc _ (Or.inl rfl)⟩
  · have left:=down (1,t₀.val-1) (iz _ (Or.inr rfl))
    have right:=down (1,t₀.val) (iz _ (Or.inl rfl))
    change H (G (1,t₀.val-1+1))<H (G (1,t₀.val-1)) at left
    change H (q 1)<H (G (1,t₀.val)) at right
    rw [center,p0] at left;rw [p0] at right
    exact ⟨q 1,q (-1),right,by simpa [q,sub_eq_add_neg] using left,arc _ (Or.inl rfl),arc _ (Or.inr rfl)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.at_every_sufficiently_far_original_unit_circle_each_low_true_fiber_seed_has_one_strictly_upward_and_one_strictly_downward_full_physical_material_turn_inside_a_prescribed_height_band
