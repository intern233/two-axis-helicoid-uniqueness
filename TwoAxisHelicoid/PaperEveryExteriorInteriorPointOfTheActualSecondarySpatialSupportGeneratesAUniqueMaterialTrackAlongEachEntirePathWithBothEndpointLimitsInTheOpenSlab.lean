import TwoAxisHelicoid.PaperAllStrictInteriorSecondarySpatialTracePointsOutsideAFixedDiskAreGenuineSameFilterLimitsOfOriginalMaterialOnTheirExactProjectionFiber
import TwoAxisHelicoid.PaperOverTheExteriorOfABoundedSecondarySlabEveryPathLiftsUniquelyFromEveryStrictInteriorMaterialSeedToAnotherStrictInteriorLimitWithItsExactTimeParametrization
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff unitInterval
theorem each_strict_interior_point_of_the_actual_secondary_spatial_trace_over_the_exterior_lifts_any_prescribed_path_with_both_material_endpoint_limits_strictly_in_the_slab
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (p:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀i,0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0)):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (p i))
    let b:=fun i=>a i/t i
    let Y:=fun i=>centeredCurvatureDilation s.position (p i) (b i)
    let Z:=fun i q=>coordinateToEuclidean (Y i q)
    let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
    let H:=fun y:E3=>inner ℝ n y
    let P:=concentrationPlaneProjection flat.1
    let L:=materialSetTrace D.l (fun i=>range (Z i))
    Tendsto o (D.l:Filter ℕ) (𝓝 w) → ∀lo∈S,∀hi∈S,
    H lo<H hi →
    ∃R>0,∀γ:I→E3,Continuous γ → (∀u,H (γ u)=H lo ∧ R<dist (P lo) (P (γ u))) →
      ∀x∈L,P x=P (γ 0) → H x∈Ioo (H lo) (H hi) →
       ∃q:ℕ→s.carrier,∃x'∈L,∃q':ℕ→s.carrier,Tendsto (fun i=>Z i (q i)) (D.l:Filter ℕ) (𝓝 x) ∧
        P x'=P (γ 1) ∧ H x'∈Ioo (H lo) (H hi) ∧ Tendsto (fun i=>Z i (q' i)) (D.l:Filter ℕ) (𝓝 x') ∧
        ∀ᶠ i in (D.l:Filter ℕ),∃f:I→s.carrier,Continuous f ∧ f 0=q i ∧ f 1=q' i ∧
          (∀u,P (Z i (f u))=P (γ u) ∧ H (Z i (f u))∈Ioo (H lo) (H hi) ∧
            f u∈OriginalProjectionChartRegion (P ∘ Z i)) ∧
          ∀ g : I → s.carrier, Continuous g → g 0 = q i → (∀ u, P (Z i (g u)) = P (γ u)) → g = f := by
  intro o b Y Z S H P L here lo low hi high ordered
  obtain ⟨r,rp,pick⟩:=all_exterior_strict_interior_secondary_material_trace_points_have_actual_original_marks_converging_on_their_own_exact_projection_fibers
    D nz wh flat normal p tp tz here lo low hi high ordered
  obtain ⟨R,Rp,track⟩:=all_exterior_paths_of_a_bounded_secondary_slab_lift_from_every_original_interior_seed_to_another_strict_interior_limit_with_unique_exact_material_continuation
    D nz wh flat normal p tp tz here lo low hi high ordered
  refine ⟨max (8*r) R,Rp.trans_le (le_max_right _ _),?_⟩
  intro γ cγ reg x xin xpr xbnd
  obtain ⟨q,cv,ev⟩:=pick (γ 0) (reg 0).1 ((le_max_left _ _).trans_lt (reg 0).2) x xin xpr xbnd
  obtain ⟨u,q',upr,ubnd,lim,_,paths⟩:=track γ cγ (fun t=>⟨(reg t).1,(le_max_right _ _).trans_lt (reg t).2⟩) x xpr xbnd q cv (ev.mono fun _ h=>h.trans xpr)
  exact ⟨q,u,materialSetTrace_contains_marked_limit (Eventually.of_forall fun i=>mem_range_self (q' i)) lim,q',cv,upr,ubnd,lim,paths⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_strict_interior_point_of_the_actual_secondary_spatial_trace_over_the_exterior_lifts_any_prescribed_path_with_both_material_endpoint_limits_strictly_in_the_slab
