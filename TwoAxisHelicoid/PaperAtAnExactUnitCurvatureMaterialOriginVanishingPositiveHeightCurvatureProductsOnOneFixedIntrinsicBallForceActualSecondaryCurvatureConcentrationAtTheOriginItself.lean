import TwoAxisHelicoid.PaperEveryGenuineNonplanarRegularPointOfATranslatedOriginalSequenceHasPositiveHeightGainAndPersistentCurvatureOnTheSameArbitrarilyShortOriginalPathInEveryPrescribedDirection
import TwoAxisHelicoid.PaperAllCurvaturesOfTheOriginalMaterialThroughARegularPointOnAnyTrueFlatLimitGermTendToZeroInTheTranslatedSecondaryScale
set_option maxHeartbeats 700000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- A regular unit-curvature material origin has a genuinely curved
successor with positive gain in each fixed direction within any
prescribed positive path budget. A vanishing variational upper
product on that one window forces genuine concentration at the origin. -/
theorem vanishing_positive_height_curvature_products_on_one_fixed_true_intrinsic_window_at_an_exact_unit_curvature_material_mark_force_genuine_secondary_curvature_concentration_at_the_origin_itself
    (s:PaperSurface)(l:Ultrafilter ℕ)(a:ℕ→ℝ)(ap:∀i,0<a i)(p:ℕ→s.carrier){n:E3}(un:‖n‖=1)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν){R:ℝ}(rp:0<R){e:ℕ→ℝ}(ez:Tendsto e (l:Filter ℕ) (𝓝 0)):
    let X:=fun i (u:s.carrier)=>a i • coordinateToEuclidean (s.position u)
    let κ:=fun i=>surfaceCurvatureScale (fun v=>a i • s.position v)
    let c:=fun i=>κ i (p i)
    let o:=fun i=>X i (p i)
    Tendsto c (l:Filter ℕ) atTop→
    (∀ᶠ i in (l:Filter ℕ),∀u:s.carrier,HasShortPhysicalPath (X i) (p i) u (R/c i)→(inner ℝ (X i u-o i) n)*κ i u≤e i)→
    (0:E3)∈ActualSecondaryCurvatureConcentrations s a (fun i=>(c i)⁻¹) o (l:Filter ℕ) := by
  intro X κ c o grow law
  by_contra free
  let t:=fun i=>if 0<c i then (c i)⁻¹ else 1
  let b:=fun i=>a i/t i
  let Y:=fun i=>centeredCurvatureDilation s.position (p i) (b i)
  let Z:=fun i=>coordinateToEuclidean ∘ Y i
  have tp(i:ℕ):0<t i:=by dsimp only [t];split <;> positivity
  have bp(i:ℕ):0<b i:=div_pos (ap i) (tp i)
  have pos:=grow.eventually_gt_atTop 0
  have same:t=ᶠ[(l:Filter ℕ)] (fun i=>(c i)⁻¹):=pos.mono fun i ci=>by dsimp only [t];rw [ite_eq_left ci]
  have reg:(0:E3)∉ActualSecondaryCurvatureConcentrations s a t o (l:Filter ℕ):=by
    intro hit
    apply free
    intro r up H
    filter_upwards [hit r up H,same] with i ⟨v,near,tall⟩ eq
    exact ⟨v,eq ▸ near,eq ▸ tall⟩
  have origin(i:ℕ):Z i (p i)=0:=by simp only [Z,Y,comp_apply,centeredCurvatureDilation,sub_self,smul_zero,map_zero]
  have atZero:Tendsto (fun i=>Z i (p i)) (l:Filter ℕ) (𝓝 0):=by simp only [origin];exact tendsto_const_nhds
  have scale(i:ℕ)(u:s.carrier):κ i u=surfaceCurvatureScale s.position u/a i:=by simpa only [sub_zero] using positive_surface_dilation_curvature s.regular_charts s.minimal (ap i) 0 u
  have curve(i:ℕ)(u:s.carrier):surfaceCurvatureScale (Y i) u=t i*κ i u:=by
    rw [centeredCurvatureDilation_curvature s.regular_charts s.minimal (p i) u (bp i),scale]
    dsimp only [b];field_simp
  have nonflat(m:E3)(mu:‖m‖=1):¬HasCenteredOriginalFlatGerm s p b l m (inner ℝ m 0) 0:=by
    intro germ
    have zero:=all_original_material_curvatures_at_marks_converging_to_a_regular_point_of_any_genuine_centered_planar_germ_tend_to_zero_in_the_secondary_scale s p p l a t ap tp reg atZero mu germ
    have contradiction:∀ᶠ i in (l:Filter ℕ),False:=by
      filter_upwards [same,pos,zero.eventually_lt_const (by norm_num:0<(1/2:ℝ))] with i eq ci low
      change surfaceCurvatureScale (Y i) (p i)<1/2 at low
      rw [curve,eq,show κ i (p i)=c i from rfl,inv_mul_cancel₀ ci.ne'] at low
      norm_num at low
    exact contradiction.exists.elim (fun _ g=>g)
  obtain ⟨δ,dp,successor⟩:=every_mark_converging_to_a_regular_nonplanar_germ_has_a_true_curved_successor_with_positive_gain_in_any_converging_direction_within_arbitrarily_small_physical_length s p p l a t ap tp normal (fun _=>n) un (fun _=>un) tendsto_const_nhds rp reg atZero nonflat
  have ev:∀ᶠ i in (l:Filter ℕ),False:=by
    filter_upwards [successor,same,pos,law,ez.eventually_lt_const (mul_pos dp dp)] with i ⟨u,path,height,curv⟩ eq ci cap tiny
    have phys(v:s.carrier):Z i v=c i • (X i v-o i):=by
      dsimp only [Z,Y,b,X,o,comp_apply,centeredCurvatureDilation]
      rw [map_smul,map_sub,←smul_sub,smul_smul,eq,div_inv_eq_mul,mul_comm]
    have back(v w:s.carrier):dist (X i v) (X i w)=(c i)⁻¹*dist (Z i v) (Z i w):=by rw [phys,phys,dist_smul₀ (c i),Real.norm_of_nonneg ci.le,dist_sub_right,←mul_assoc,inv_mul_cancel₀ ci.ne',one_mul]
    change HasShortPhysicalPath (Z i) (p i) u R at path
    have limit:=cap u (by simpa only [div_eq_inv_mul] using path.of_dist_scale (inv_pos.mpr ci) back)
    change δ≤ inner ℝ n (Z i u-Z i (p i)) at height
    rw [origin,sub_zero,phys,real_inner_comm (c i • (X i u-o i)) n,real_inner_smul_left] at height
    have scaled:=positive_surface_dilation_curvature s.regular_charts s.minimal (bp i) 0 u
    simp only [sub_zero] at scaled
    change δ ≤ surfaceCurvatureScale (fun w=>b i • s.position w) u at curv
    rw [scaled] at curv
    have form:surfaceCurvatureScale s.position u/b i=(c i)⁻¹*κ i u:=by dsimp only [b];rw [eq,scale];field_simp
    rw [form] at curv
    have gain:=mul_le_mul height curv dp.le (dp.le.trans height)
    have product:(c i*inner ℝ (X i u-o i) n)*((c i)⁻¹*κ i u)=inner ℝ (X i u-o i) n*κ i u:=by field_simp
    rw [product] at gain
    exact tiny.not_ge (gain.trans limit)
  exact ev.exists.elim (fun _ g=>g)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.vanishing_positive_height_curvature_products_on_one_fixed_true_intrinsic_window_at_an_exact_unit_curvature_material_mark_force_genuine_secondary_curvature_concentration_at_the_origin_itself
