import TwoAxisHelicoid.PaperEveryFarOriginalMaterialMarkInOneFixedCentralPolarWindowLiesAtItsExactPrescribedParameterOnAGenuineEmbeddedOrderedSpiralInTheSamePhysicalPlane
import TwoAxisHelicoid.PaperAtEveryFixedFarPhysicalEquatorialAnnulusOfAnOriginalUnmarkedMinimalTorusAllDistinctMaterialSheetsHaveACommonPositiveTrueHeightSeparationAcrossAllItsFibers
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology RealInnerProductSpace

theorem at_every_sufficiently_far_original_cylinder_each_low_material_mark_admits_an_actual_entire_turn_in_either_prescribed_angular_orientation_inside_one_fixed_thin_height_band
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){m:E3}(mu:‖m‖=1)
    (fixed:originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) m)
    {ε:ℝ}(ep:0<ε):
    let X:=coordinateToEuclidean ∘ s.position
    let P:=concentrationPlaneProjection mu
    ∃d>0,∃δ>0,∀a∈Ioo (0:ℝ) δ,∀θ:OrientationCircle,∀p:s.carrier,
    let H:=fun q:s.carrier=>inner ℝ (a • X q) m
    |H p|<d → P (a • X p)=orientationRay θ →
      ∀sign:ℝ,sign=1 ∨ sign= -1 → ∃γ:C(unitInterval,s.carrier),γ 0=p ∧
        ∀t:unitInterval,P (a • X (γ t))=orientationRay (θ+((sign*t.val:ℝ):OrientationCircle)) ∧ |H (γ t)|<ε:=by
  intro X P
  obtain ⟨d,dp,δ,δp,go⟩:=every_sufficiently_low_original_material_mark_over_a_far_fixed_polar_rectangle_lies_at_its_prescribed_parameter_of_a_strictly_ordered_embedded_spiral s normal mu fixed (lo:=1) (hi:=1) (B:=4) zero_lt_one ⟨le_rfl,le_rfl⟩ (by norm_num) ep
  refine ⟨d,dp,δ,δp,?_⟩
  intro a ab θ p H low foot
  let t₀:=AddCircle.equivIco (1:ℝ) 1 θ
  have raw:t₀.val∈Ico (1:ℝ) 2:=⟨t₀.property.1,by linarith only [show t₀.val<1+1 from t₀.property.2]⟩
  have coe:((t₀.val:ℝ):OrientationCircle)=θ:=AddCircle.coe_equivIco
  let D:=Icc (1:ℝ) 1 ×ˢ Icc (0:ℝ) 4
  let v:D:=⟨(1,t₀.val),⟨⟨le_rfl,le_rfl⟩,by constructor <;> linarith only [raw.1,raw.2]⟩⟩
  obtain ⟨_,_,G,mark,emb,geo,_,_⟩:=go a ab v p low (by change P (a • X p)=(1:ℝ) • orientationRay ((t₀.val:ℝ):OrientationCircle);rwa [one_smul,coe])
  have cG:ContinuousOn G D:=continuousOn_iff_continuous_domRestrict.mpr emb.continuous
  intro sign sg
  let key:unitInterval→ℝ×ℝ:=fun t=>(1,t₀.val+sign*t.val)
  have mem(t:unitInterval):key t∈D:=by
    refine ⟨⟨le_rfl,le_rfl⟩,?_⟩
    change t₀.val+sign*t.val∈Icc (0:ℝ) 4
    rcases sg with eq|eq <;> rw [eq] <;> constructor <;> linarith only [raw.1,raw.2,t.property.1,t.property.2]
  have ck:Continuous key:=continuous_const.prodMk (continuous_const.add (continuous_const.mul continuous_subtype_val))
  let γ:C(unitInterval,s.carrier):=⟨fun t=>G (key t),cG.comp_continuous ck mem⟩
  refine ⟨γ,?_,?_⟩
  · change G (1,t₀.val+sign*(0:ℝ))=p;rw [mul_zero,add_zero];exact mark
  · intro t
    obtain ⟨ht,_,pos⟩:=geo (key t) (mem t)
    refine ⟨?_,ht.trans_le (min_le_right _ _)⟩
    change P (a • X (G (key t)))=_
    change a • X (G (key t))=concentrationPlaneInclusion mu ((1:ℝ) • orientationRay ((t₀.val+sign*t.val:ℝ):OrientationCircle))+H (G (key t)) • m at pos
    rw [pos,one_smul,map_add,map_smul,show P m=0 from (concentrationPlaneProjection_properties mu).2.1,smul_zero,add_zero,(concentrationPlaneProjection_properties mu).1,AddCircle.coe_add,coe]

/-- A positive separation of distinct material levels prohibits any change
in the order of two continuous levels over a connected parameter space. -/
theorem two_continuous_real_material_levels_with_a_uniform_gap_whenever_distinct_keep_their_order_on_an_entire_connected_parameter_space
    {T:Type*}[TopologicalSpace T][PreconnectedSpace T]{f g:T→ℝ}
    (cf:Continuous f)(cg:Continuous g){d:ℝ}(dp:0<d)(sep:∀t,f t≠g t→d≤|g t-f t|)
    {o:T}(before:f o<g o):∀t,f t<g t:=by
  intro t
  by_contra! crossed
  have start:=sep o before.ne
  rw [abs_of_nonneg (sub_nonneg.mpr before.le)] at start
  obtain ⟨v,hit⟩:=intermediate_value_univ (f:=fun k=>g k-f k) t o (cg.sub cf) (show d/2∈Icc (g t-f t) (g o-f o) from ⟨by linarith only [crossed,dp],by linarith only [dp,start]⟩)
  change g v-f v=d/2 at hit
  have neq:f v≠g v:=by intro eq;rw [eq,sub_self] at hit;linarith only [hit,dp]
  have impossible:=sep v neq
  rw [hit,abs_of_pos (half_pos dp)] at impossible
  linarith only [impossible,dp]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.at_every_sufficiently_far_original_cylinder_each_low_material_mark_admits_an_actual_entire_turn_in_either_prescribed_angular_orientation_inside_one_fixed_thin_height_band
#print axioms TwoAxisHelicoid.Paper.two_continuous_real_material_levels_with_a_uniform_gap_whenever_distinct_keep_their_order_on_an_entire_connected_parameter_space
