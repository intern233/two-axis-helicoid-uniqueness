import TwoAxisHelicoid.PaperOverTheExteriorOfABoundedSecondarySlabEveryPathLiftsUniquelyFromEveryStrictInteriorMaterialSeedToAnotherStrictInteriorLimitWithItsExactTimeParametrization
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff unitInterval
/-- The terminal-point theorem for subpaths and uniqueness of the original
lift force the interior limit at every time of any chosen material lift. -/
theorem every_time_sample_of_any_continuous_original_lift_of_an_exterior_path_from_a_strict_slab_seed_converges_on_the_same_filter_to_a_strict_interior_material_trace_point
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
      ∀x:E3,P x=P (γ 0) → H x∈Ioo (H lo) (H hi) → ∀q:ℕ→s.carrier,
      Tendsto (fun i=>Z i (q i)) (D.l:Filter ℕ) (𝓝 x) →
      (∀ᶠ i in (D.l:Filter ℕ),P (Z i (q i))=P (γ 0)) →
      ∀f:ℕ→I→s.carrier,(∀ᶠ i in (D.l:Filter ℕ),Continuous (f i) ∧ f i 0=q i ∧ ∀u,P (Z i (f i u))=P (γ u)) →
      ∀u:I,∃v∈L,P v=P (γ u) ∧ H v∈Ioo (H lo) (H hi) ∧ Tendsto (fun i=>Z i (f i u)) (D.l:Filter ℕ) (𝓝 v) := by
  intro o b Y Z S H P L here lo low hi high ordered
  obtain ⟨R,Rp,track⟩:=all_exterior_paths_of_a_bounded_secondary_slab_lift_from_every_original_interior_seed_to_another_strict_interior_limit_with_unique_exact_material_continuation
    D nz wh flat normal p tp tz here lo low hi high ordered
  refine ⟨R,Rp,?_⟩
  intro γ cγ reg x pr inside q cv ev f lifts u
  let j:=fun v:I=>u*v
  have cj:Continuous j:=continuous_const.mul continuous_id
  have j0:j 0=0:=mul_zero _
  have j1:j 1=u:=mul_one _
  obtain ⟨v,q',proj,band,lim,_,paths⟩:=track (γ ∘ j) (cγ.comp cj) (fun t=>reg _) x (by simpa only [comp_apply,j0] using pr) inside
    q cv (by simpa only [comp_apply,j0] using ev)
  have matched:∀ᶠ i in (D.l:Filter ℕ),q' i=f i u:=by
    filter_upwards [paths,lifts] with i ⟨g,_,_,finish,_,unique⟩ ⟨cf,start,law⟩
    have eq:f i ∘ j=g:=unique (f i ∘ j) (cf.comp cj) (by simpa only [comp_apply,j0] using start) (fun t=>law _)
    have e:=congrFun eq 1
    simpa only [comp_apply,j1] using (e.trans finish).symm
  refine ⟨v,materialSetTrace_contains_marked_limit (Eventually.of_forall fun i=>mem_range_self (q' i)) lim,?_,band,lim.congr' (matched.mono fun i h=>congrArg (Z i) h)⟩
  simpa only [comp_apply,j1] using proj
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_time_sample_of_any_continuous_original_lift_of_an_exterior_path_from_a_strict_slab_seed_converges_on_the_same_filter_to_a_strict_interior_material_trace_point
