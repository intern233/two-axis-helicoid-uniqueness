import TwoAxisHelicoid.PaperOneActualTwoArmSphereLimitHasOriginalRadialMarksAlongItsOwnFilter
import TwoAxisHelicoid.PaperFirstMergerRegularLeafIsSphereTangentAndNonplanar
import TwoAxisHelicoid.PaperAllMaterialCurvatureVanishesOnOneFlatLeaf
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- At the common limit of the two *specified* macroscopic original
components, a regular leaf really is nonplanar and tangent to the unit sphere. -/
theorem TwoArmFirstMergerContact.regular_common_radial_contact_is_nonplanar_sphere_tangent
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}{D:FirstMergerRawBlowdown s core a}(C:TwoArmFirstMergerContact D)
    (marks:∀ᶠ i in (D.l:Filter ℕ),TrueRadialTwoArmMark s core (D.marks.point i) (C.edge i) (C.domain i))
    (regular:C.x∉D.P):
    (∀v:Fin 3→ℝ,v∈D.atlas.tangentPlane C.x ↔ inner ℝ (coordinateToEuclidean v) C.x=0) ∧
    ¬∃m:E3,‖m‖=1 ∧ ∀y∈D.atlas.leaf C.x,∀v∈D.atlas.tangentPlane y,inner ℝ (coordinateToEuclidean v) m=0:=by
  have xr:C.x∈D.L\D.P:=⟨C.support,regular⟩
  let X:=coordinateToEuclidean ∘ s.position
  let Z:=fun i=>a i • X (C.edge i)
  have cv:Tendsto Z (D.l:Filter ℕ) (𝓝 C.x):=C.edgeConverges
  have cn:Tendsto (fun i=>‖Z i‖) (D.l:Filter ℕ) (𝓝 1):=C.sphere ▸ cv.norm
  have zmag(i:ℕ):‖Z i‖=a i*‖X (C.edge i)‖:=by change ‖a i • X (C.edge i)‖=_;rw [norm_smul,Real.norm_of_nonneg (D.marks.positive i).le]
  refine ⟨?_,?_⟩
  swap
  · rintro ⟨m,m1,flat⟩
    obtain ⟨δ,dp,small⟩:=all_actual_sheets_near_one_flat_leaf_have_vanishing_rescaled_curvature D.atlas D.finer D.regular D.outside xr m1 flat (by norm_num:0<(1/4:ℝ))
    obtain ⟨i,large,cap,near,hi⟩:=(marks.and (small.and (((Metric.tendsto_nhds.mp cv) δ dp).and (cn.eventually_lt_const (by norm_num: (1:ℝ)<2))))).exists
    have upper:=cap (C.edge i) near
    have lower:=mul_lt_mul_of_pos_left large.2.2.1 (D.marks.positive i)
    change a i*(1/2)<a i*(‖X (C.edge i)‖*surfaceCurvatureScale s.position (C.edge i)) at lower
    rw [←mul_assoc,←zmag] at lower
    nlinarith only [upper,lower,mul_le_mul_of_nonneg_right hi.le (surfaceCurvatureScale_nonnegative s.position (C.edge i))]
  obtain ⟨N,hN⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  obtain ⟨_,un,orth⟩:=original_geometric_normal_in_physical_chart s rfl hN
  let Q:=D.atlas.patches C.x xr
  let v0:=euclideanUnitChartNormal Q.position 0
  obtain ⟨σ,sg,lim⟩:=regular_seq_unit_normal_tendsto un orth D.atlas D.finer D.regular D.hits D.outside xr cv
  change Tendsto (fun i=>N (X (C.edge i))) (D.l:Filter ℕ) (𝓝 (σ • v0)) at lim
  let U:=fun i=>(‖Z i‖)⁻¹ • Z i
  have cu:Tendsto U (D.l:Filter ℕ) (𝓝 C.x):=by simpa only [inv_one,one_smul] using (cn.inv₀ one_ne_zero).smul cv
  have value(i:ℕ):U i=‖X (C.edge i)‖⁻¹ • X (C.edge i):=by
    change (‖Z i‖)⁻¹ • (a i • X (C.edge i))=_
    rw [zmag,smul_smul,mul_inv_rev,mul_assoc,inv_mul_cancel₀ (D.marks.positive i).ne',mul_one]
  have orients:∀ᶠ i in (D.l:Filter ℕ),N (X (C.edge i))=U i ∨ N (X (C.edge i))= -(U i):=by
    filter_upwards [marks] with i hi
    rw [value];exact hi.2.2.2 N hN
  have sign:C.x=v0 ∨ C.x= -v0:=by
    rcases D.l.eventually_or.mp orients with plus|minus
    · have eq:C.x=σ • v0:=tendsto_nhds_unique cu (lim.congr' plus)
      rcases sg with rfl|rfl
      · exact Or.inl (by simpa only [one_smul] using eq)
      · exact Or.inr (by simpa only [neg_one_smul] using eq)
    · have eq:-C.x=σ • v0:=tendsto_nhds_unique cu.neg (lim.congr' minus)
      rcases sg with rfl|rfl
      · exact Or.inr (by simpa only [one_smul,neg_neg] using congrArg Neg.neg eq)
      · exact Or.inl (by simpa only [neg_one_smul,neg_neg] using congrArg Neg.neg eq)
  have z0:(0:ℂ)∈ball 0 (1/4096):=mem_ball_self (by norm_num)
  let e:OpenPartialHomeomorph ℂ ℂ:=(Homeomorph.refl ℂ).toOpenPartialHomeomorph
  intro v
  rw [←D.atlas.tangentPlane_eq_of_patch xr Q z0 Q.center]
  have tests:=chartEuclideanTangent_iff_unitNormal (F:=Q.position) (e:=e) (Q.regular 0 z0) (coordinateToEuclidean v)
  have eq:v∈(fderiv ℝ Q.position 0).range ↔ inner ℝ (coordinateToEuclidean v) v0=0:=by
    constructor
    · rintro ⟨w,hw⟩
      exact tests.mp ⟨w,congrArg coordinateToEuclidean hw⟩
    · intro h
      obtain ⟨w,hw⟩:=tests.mpr h
      exact ⟨w,surfaceCartesianEquiv.symm.injective hw⟩
  rcases sign with h|h
  · exact eq.trans (by rw [h])
  · exact eq.trans (by rw [h,inner_neg_right,neg_eq_zero])
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.TwoArmFirstMergerContact.regular_common_radial_contact_is_nonplanar_sphere_tangent

