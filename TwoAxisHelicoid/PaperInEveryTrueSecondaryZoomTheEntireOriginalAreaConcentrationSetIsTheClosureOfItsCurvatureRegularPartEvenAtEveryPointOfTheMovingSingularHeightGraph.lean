import TwoAxisHelicoid.PaperTheTrueRescaledRiemannianAreaConcentrationSetOfArbitrarilyMovingOriginalMinimalSurfacesObeysTheTwoPlaneMaximumPrincipleAtEveryPoint
import TwoAxisHelicoid.PaperInEverySecondaryZoomNearANonzeroOriginalFirstMergerFlatLevelTheEntireTrueCurvatureSingularSetIsOneProperClosedBilipschitzGraphOverItsTrueNormalHeights
import TwoAxisHelicoid.PaperRawSingularSetCannotSupportTwoPlaneMaximumPrinciple
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff ENNReal
/-- The moving singular height graph has no relatively open portion of
the actual area concentration set, including at the moving origin. -/
theorem every_area_concentration_point_in_any_actual_secondary_zoom_at_a_first_merger_is_approached_by_true_curvature_regular_area_concentration_points
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    {t:ℕ→ℝ}(tp:∀i,0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0))
    {o:ℕ→E3}(ow:Tendsto o (D.l:Filter ℕ) (𝓝 w)):
    let b:=fun i=>a i/t i
    let Z:=fun i (q:s.carrier)=>(t i)⁻¹ • (a i • coordinateToEuclidean (s.position q)-o i)
    let C:=areaConcentrationSet (fun i U=>(ENNReal.ofReal (b i))^2*s.physicalRiemannianArea ((Z i) ⁻¹' U)) (D.l:Filter ℕ)
    let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
    closure (C \ S)=C := by
  intro b Z C S
  let v:=fun i=>(t i)⁻¹ • o i
  have raw(i:ℕ)(q:s.carrier):Z i q=b i • coordinateToEuclidean (s.position q)-v i:=by
    change (t i)⁻¹ • (a i • _-o i)=_
    rw [smul_sub,smul_smul,mul_comm,←div_eq_mul_inv]
  let m:=fun i (U:Set E3)=>(ENNReal.ofReal (b i))^2*s.physicalRiemannianArea ((Z i) ⁻¹' U)
  have cl:IsClosed C:=areaConcentrationSet_closed m (D.l:Filter ℕ)
  have no:∀z∈C,¬HasStrictTwoPlaneMaximum C z:=by
    have test:=s.the_actual_area_concentration_set_of_arbitrary_moving_centered_rescalings_has_no_strict_two_plane_maximum_anywhere D.l b (fun i=>div_pos (D.marks.positive i) (tp i)) v
    have eq:Z=(fun i q=>b i • coordinateToEuclidean (s.position q)-v i):=funext fun i=>funext (raw i)
    simpa only [C,eq] using test
  obtain ⟨γ,gp,all⟩:=the_entire_genuine_curvature_concentration_set_in_every_secondary_zoom_about_a_nonzero_flat_level_of_a_first_merger_is_a_single_proper_closed_lipschitz_graph_over_its_normal_heights
  obtain ⟨_,bd,single,_,_,_⟩:=all D nz wh flat normal (.of_forall tp) tz ow
  apply Subset.antisymm (closure_minimal sdiff_subset cl)
  intro x hx
  by_cases xs:x∉S
  · exact subset_closure ⟨hx,xs⟩
  have memS:x∈S:=not_not.mp xs
  let H:=innerSL ℝ n
  have hn:H≠0:=by
    intro h
    have eq:=congrArg (fun f:E3→L[ℝ]ℝ=>f n) h
    change inner ℝ n n=0 at eq
    rw [real_inner_self_eq_norm_sq,flat.1,one_pow] at eq
    norm_num at eq
  have fval(y:E3):H y=inner ℝ y n:=by change inner ℝ n y=inner ℝ y n;exact real_inner_comm y n
  have inj:InjOn H S:=fun y hy z hz eq=>single hy hz ((fval y).symm.trans (eq.trans (fval z)))
  have est:∀y∈S,∀z∈S,‖z-y‖≤(1/γ)*|H (z-y)|:=by
    intro y hy z hz
    have bb:=bd z hz y hy
    change γ*dist z y≤|inner ℝ z n-inner ℝ y n| at bb
    rw [dist_eq_norm,←fval z,←fval y,←H.map_sub] at bb
    calc
      _≤|H (z-y)|/γ:=(le_div_iff₀ gp).mpr (by simpa only [mul_comm] using bb)
      _=_:=by ring
  obtain ⟨G,K,lip,inv,agree,_⟩:=entire_lipschitz_graph_of_single_projection (show S.Nonempty from ⟨x,memS⟩) H hn (one_div_pos.mpr gp) inj est
  by_contra missing
  obtain ⟨r,rp,out⟩:=Metric.mem_nhds_iff.mp (isClosed_closure.isOpen_compl.mem_nhds missing)
  have gr(y:E3)(hy:y∈C∩ball x r):G (H y)=y:=by
    apply agree
    by_contra avoid
    exact out hy.2 (subset_closure ⟨hy.1,avoid⟩)
  obtain ⟨q,hq,contact⟩:=closed_subset_of_lipschitz_height_graph_has_two_plane_maximum cl hx rp H G lip inv gr
  exact no q hq.1 contact
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_area_concentration_point_in_any_actual_secondary_zoom_at_a_first_merger_is_approached_by_true_curvature_regular_area_concentration_points
