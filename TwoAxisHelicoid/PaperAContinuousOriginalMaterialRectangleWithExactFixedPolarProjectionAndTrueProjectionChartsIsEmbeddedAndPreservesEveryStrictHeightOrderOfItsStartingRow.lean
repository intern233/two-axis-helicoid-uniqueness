import TwoAxisHelicoid.PaperAChangeOfNonzeroOriginalSpatialScalePreservesAllTrueMaterialProjectionChartRegionsOfOneFixedPhysicalPlane
import TwoAxisHelicoid.PaperAContinuousTransversePhysicalSectionSeparatesTheTwoSidesForEveryActualMaterialPathWhoseHorizontalProjectionRemainsInItsDisk

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- No angular parameter can switch material sheets along the radial
continuation. The true projection charts separate all lifted rays, even
when their planar angles differ by any number of full turns. -/
theorem a_continuous_fixed_frame_original_material_rectangle_with_local_projection_charts_and_an_injective_inner_row_is_embedded_and_preserves_all_initial_strict_fiber_height_orders
    {M T:Type*}[TopologicalSpace M][T2Space M][TopologicalSpace T][CompactSpace T]
    (Y:M→E3)(yc:Continuous Y)(yi:Injective Y){m:E3}(mu:‖m‖=1)
    (ray:T→ℂ)(unit:∀y,‖ray y‖=1){R:ℝ}(_rp:1≤R)(F:C(ℝ×T,M))
    (inject:Injective (fun y:T=>F (1,y))):
    let P:=concentrationPlaneProjection mu
    let H:=fun p:M=>inner ℝ (Y p) m
    (∀r∈Icc (1:ℝ) R,∀y,P (Y (F (r,y)))=r • ray y ∧ F (r,y)∈OriginalProjectionChartRegion (P ∘ Y)) →
      IsClosedEmbedding (fun z:Icc (1:ℝ) R × T=>F (z.1.val,z.2)) ∧
        ∀y z:T,ray y=ray z → H (F (1,y))<H (F (1,z)) →
          ∀r∈Icc (1:ℝ) R,H (F (r,y))<H (F (r,z)) := by
  intro P H law
  have radius(r:ℝ)(hr:r∈Icc (1:ℝ) R)(y:T):‖P (Y (F (r,y)))‖=r:=by
    rw [(law r hr y).1,norm_smul,Real.norm_of_nonneg (zero_le_one.trans hr.1),unit,mul_one]
  have rows(r:ℝ)(hr:r∈Icc (1:ℝ) R):Injective (fun y:T=>F (r,y)):=by
    intro y z equal
    change F (r,y)=F (r,z) at equal
    by_contra different
    have sr:r • ray y=r • ray z:=by rw [←(law r hr y).1,←(law r hr z).1,equal]
    have rays:ray y=ray z:=smul_right_injective _ (zero_lt_one.trans_le hr.1).ne' sr
    let c:=fun t:unitInterval=>1+(t:ℝ)*(r-1)
    have cc:Continuous c:=continuous_const.add (continuous_subtype_val.mul continuous_const)
    have ins(t:unitInterval):c t∈Icc (1:ℝ) R:=by
      have l:=mul_nonneg t.2.1 (sub_nonneg.mpr hr.1)
      have h:=mul_le_mul_of_nonneg_right t.2.2 (sub_nonneg.mpr hr.1)
      dsimp [c];constructor <;> linarith only [l,h,hr.2]
    let gy:=fun t:unitInterval=>F (c t,y)
    let gz:=fun t:unitInterval=>F (c t,z)
    have c0:c 0=1:=by simp [c]
    have c1:c 1=r:=by simp [c]
    have orig:gy 0≠gz 0:=by dsimp only [gy,gz];rw [c0];exact fun eq=>different (inject eq)
    have no:=two_continuous_material_lifts_of_one_path_cannot_meet_once_after_distinct_starts (P ∘ Y)
      (f:=gy) (g:=gz) (F.continuous.comp (cc.prodMk continuous_const)) (F.continuous.comp (cc.prodMk continuous_const))
      (by intro t;change P (Y (F (c t,y)))=P (Y (F (c t,z)));rw [(law _ (ins t) y).1,(law _ (ins t) z).1,rays])
      (by intro t;obtain ⟨e,ep,agrees⟩:=(law _ (ins t) z).2;exact ⟨e.source,e.open_source.mem_nhds ep,fun w hw v hv eq=>e.injOn hw hv ((agrees hw).symm.trans (eq.trans (agrees hv)))⟩) orig 1
    exact no (by simpa only [gy,gz,c1] using equal)
  have emb: IsClosedEmbedding (fun z:Icc (1:ℝ) R × T=>F (z.1.val,z.2)):=by
    apply (F.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).isClosedEmbedding
    rintro ⟨r,y⟩ ⟨r',z⟩ eq
    change F (r.val,y)=F (r'.val,z) at eq
    have same:r.val=r'.val:=by rw [←radius _ r.property y,←radius _ r'.property z,eq]
    have et:r=r':=Subtype.ext same
    subst r'
    exact Prod.ext rfl (rows r.val r.property eq)
  refine ⟨emb,?_⟩
  intro y z rays start r hr
  have dis:y≠z:=by rintro rfl;exact start.false
  have hcont(y:T):Continuous (fun r:ℝ=>H (F (r,y))):=(yc.comp (F.continuous.comp (continuous_id.prodMk continuous_const))).inner continuous_const
  by_contra! ending
  let g:=fun b:ℝ=>H (F (b,z))-H (F (b,y))
  have gc:Continuous g:=(hcont z).sub (hcont y)
  obtain ⟨b,hb,zero⟩:=(isPreconnected_Icc (a:=(1:ℝ)) (b:=r)).intermediate_value (show r∈Icc (1:ℝ) r from ⟨hr.1,le_rfl⟩) (show 1∈Icc (1:ℝ) r from ⟨le_rfl,hr.1⟩) gc.continuousOn (show (0:ℝ)∈Icc (g r) (g 1) from ⟨sub_nonpos.mpr ending,(sub_pos.mpr start).le⟩)
  have bR:b∈Icc (1:ℝ) R:=⟨hb.1,hb.2.trans hr.2⟩
  have height:H (F (b,z))=H (F (b,y)):=sub_eq_zero.mp zero
  have same:Y (F (b,y))=Y (F (b,z)):=by
    apply plane_projection_and_height_separate_points mu
    · rw [(law _ bR y).1,(law _ bR z).1,rays]
    · exact height.symm
  exact dis (rows b bR (yi same))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_continuous_fixed_frame_original_material_rectangle_with_local_projection_charts_and_an_injective_inner_row_is_embedded_and_preserves_all_initial_strict_fiber_height_orders
