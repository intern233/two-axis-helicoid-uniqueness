import TwoAxisHelicoid.PaperMaterialPathsTrappedByTheirTangentSections
import TwoAxisHelicoid.PaperTrueProjectionOfScaledNoncoreDisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Manifold
open scoped Topology ContDiff RealInnerProductSpace Manifold unitInterval

/-- Quantitative flatness of an entire bounded path component from a deep
noncore point. The path may have infinite variation. -/
theorem every_bounded_material_path_from_deep_noncore_stays_in_its_flat_sheet :
    ∃ε C:ℝ,0<ε ∧ 0<C ∧ ∀(s:PaperSurface)(core:s.carrier){N:E3→E3},IsGeometricUnitNormalField s.image N→
    let X:=coordinateToEuclidean ∘ s.position
    ∃B:ℝ,0<B ∧ ∀R:ℝ,B≤R→∀p:s.carrier,p∉connectedComponentIn (X ⁻¹' ball 0 R) core→
      let d:=‖X p‖
      let Y:=fun q:s.carrier=>d⁻¹ • X q
      let m:=N (X p)
      0<d→∀T:ℝ,0<T→(1+4*T)*(d/R)<ε→(4*C*T)*(d/R)≤1/4→
      ∀γ:C(unitInterval,s.carrier),γ 0=p→(∀t,dist (Y (γ t)) (Y p)<T)→∀t:unitInterval,
        |inner ℝ (Y (γ t)-Y p) m|≤16*C*(d/R)*T^2 ∧
        ‖N (X (γ t))-m‖≤4*C*(d/R)*T:=by
  obtain ⟨ε,C,ep,cp,data⟩:=original_noncore_graph_sections_at_position_scale
  refine ⟨ε,C,ep,cp,?_⟩
  intro s core N normal X
  obtain ⟨B,bp,rows⟩:=data s core normal
  refine ⟨B,bp,?_⟩
  intro R large p miss d Y m dp T tp room angle
  have rp:=bp.trans_le large
  have frac:0≤d/R:=div_nonneg dp.le rp.le
  obtain ⟨f,f0,fc,graph⟩:=rows R large p miss dp T tp room angle
  have un:‖m‖=1:=normal.unit _ ⟨p,rfl⟩
  intro γ init confined
  have trapped:=true_tangent_section_traps_all_continuous_material_paths s normal (inv_pos.mpr dp) p un f f0 fc (by
    intro u hu tan
    obtain ⟨_,_,turn,pr⟩:=graph u hu tan
    have small:‖u‖≤T:=(mem_ball_zero_iff.mp hu).le
    have cf:0≤4*C*(d/R):=by positivity
    have bd:4*C*(d/R)*‖u‖≤1/4:=(mul_le_mul_of_nonneg_left small cf).trans (by convert angle using 1; ring)
    have near:=abs_le.mp (unit_normal_close_implies_lift_cutoff un (turn.trans bd))
    exact ⟨pr,lt_of_lt_of_le (by linarith only [near.1] : 0 < inner ℝ m (N (X (f u)))) (le_abs_self _)⟩) γ init confined
  intro t
  obtain ⟨u,hu,tan,e⟩:=trapped t
  obtain ⟨_,flat,turn,_⟩:=graph u hu tan
  have small:‖u‖≤T:=(mem_ball_zero_iff.mp hu).le
  have cf:0≤4*C*(d/R):=by positivity
  have cs:0≤16*C*(d/R):=by positivity
  rw [←e]
  refine ⟨?_,turn.trans (mul_le_mul_of_nonneg_left small cf)⟩
  have dot:inner ℝ (Y (f u)-(Y p+u)) m=inner ℝ (Y (f u)-Y p) m:=by
    rw [inner_sub_left,inner_add_left,tan,add_zero,inner_sub_left]
  rw [←dot]
  exact (abs_real_inner_le_norm _ _).trans (by
    rw [un,mul_one,←dist_eq_norm]
    exact flat.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) small 2) cs))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_bounded_material_path_from_deep_noncore_stays_in_its_flat_sheet
