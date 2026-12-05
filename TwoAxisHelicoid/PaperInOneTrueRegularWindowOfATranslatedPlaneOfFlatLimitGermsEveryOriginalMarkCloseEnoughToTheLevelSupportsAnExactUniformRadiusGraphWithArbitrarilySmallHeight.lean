import TwoAxisHelicoid.PaperTheTrueApproximantsOfEveryFlatTranslatedOriginalLimitDiskHaveUniformlyLowSingleValuedProjectedMaterialSectionsThroughTheirOwnExactCenters
import TwoAxisHelicoid.PaperOneTrueSpatialCurvatureWindowOfTheMovingOriginalMaterialYieldsUniformCommonFilterMinimalLimitDisksWithOneRadiusAndPhysicalChordConstantsAtAllItsMarks
import TwoAxisHelicoid.PaperSameFilterDivergingDiagonal

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff

/-- The allowed projection radius is fixed before the height tolerance is
chosen. Every sufficiently low actual material seed in the guarded window
has an exact single-valued section based at the seed itself. -/
theorem every_low_original_seed_under_a_whole_plane_of_flat_translated_germs_has_one_uniform_projected_disk_with_any_fixed_height_tolerance
    (s:PaperSurface)(q:ℕ→s.carrier)(b:ℕ→ℝ)(l:Ultrafilter ℕ)(finer:(l:Filter ℕ)≤atTop)(bp:∀i,0<b i)
    {n:E3}(un:‖n‖=1)(h:ℝ)(x:E3){R:ℝ}(rp:0<R)(B:ℝ)
    (flat:∀y:E3,inner ℝ n y=h→HasCenteredOriginalFlatGerm s q b l n h y):
    let Y:=fun i=>centeredCurvatureDilation s.position (q i) (b i)
    let Z:=fun i=>coordinateToEuclidean ∘ Y i
    let P:=concentrationPlaneProjection un
    (∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,dist (Z i p) x<R→surfaceCurvatureScale (Y i) p≤B) →
    ∃d>0,∀ε>0,∃η>0,∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,dist (Z i p) x<R/2→
      |inner ℝ n (Z i p)-h|<η →
      ∃g:ℂ→s.carrier,ContinuousOn g (ball (P (Z i p)) d) ∧ g (P (Z i p))=p ∧
        ∀z∈ball (P (Z i p)) d,P (Z i (g z))=z ∧ |inner ℝ n (Z i (g z))-h|<ε := by
  classical
  intro Y Z P bounds
  obtain ⟨δ,dp,dr,make⟩:=one_true_spatial_window_curvature_bound_on_every_original_material_sheet_yields_one_uniform_limit_patch_radius_and_bilipschitz_chord_constants_for_all_translated_marks
  obtain ⟨μ,mp,chart⟩:=make (R/2) (half_pos rp) B
  let c:=μ⁻¹/4
  have cp:0<c:=div_pos (inv_pos.mpr mp) (by norm_num)
  let d:=(c/2)*δ
  have pos:0<d:=mul_pos (half_pos cp) dp
  refine ⟨d,pos,?_⟩
  intro ε ep
  let Good:=fun i (p:s.carrier)=>∃g:ℂ→s.carrier,ContinuousOn g (ball (P (Z i p)) d) ∧ g (P (Z i p))=p ∧
    ∀z∈ball (P (Z i p)) d,P (Z i (g z))=z ∧ |inner ℝ n (Z i (g z))-h|<ε
  change ∃η>0,∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,dist (Z i p) x<R/2→|inner ℝ n (Z i p)-h|<η→Good i p
  by_contra fail
  let e:=fun k:ℕ=>1/((k:ℝ)+1)
  let Bad:=fun k i (p:s.carrier)=> dist (Z i p) x<R/2 ∧ |inner ℝ n (Z i p)-h|<e k ∧ ¬Good i p
  have each(k:ℕ):∀ᶠ i in (l:Filter ℕ),∃p,Bad k i p:=by
    have posE:0<e k:=by dsimp only [e];positivity
    have no:¬∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,dist (Z i p) x<R/2→|inner ℝ n (Z i p)-h|<e k→Good i p:=fun ev=>fail ⟨e k,posE,ev⟩
    filter_upwards [Ultrafilter.eventually_not.mpr no] with i bad
    push Not at bad
    exact bad
  obtain ⟨k,far,ex⟩:=diverging_diagonal_of_eventually_each finer (fun k i=>∃p,Bad k i p) each
  let p:=fun i=>if choose:∃p,Bad (k i) i p then choose.choose else q i
  have bad:∀ᶠ i in (l:Filter ℕ),Bad (k i) i (p i):=by
    filter_upwards [ex] with i hi
    simpa only [p,dite_eq_left hi] using hi.choose_spec
  have comp:IsCompact (closedBall x (R/2)):=isCompact_closedBall _ _
  obtain ⟨y,_,cv⟩:=comp.ultrafilter_le_nhds' (l.map (fun i=>Z i (p i))) (bad.mono fun i f=>mem_closedBall.mpr f.1.le)
  have cc:Tendsto (fun i=>Z i (p i)) (l:Filter ℕ) (𝓝 y):=cv
  have hh:Tendsto (fun i=>inner ℝ n (Z i (p i))) (l:Filter ℕ) (𝓝 h):=by
    apply Metric.tendsto_nhds.mpr
    intro η hp
    filter_upwards [bad,((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp far).eventually_lt_const hp] with i f small
    exact (Real.dist_eq _ _).trans_lt (f.2.1.trans small)
  have level:inner ℝ n y=h:=tendsto_nhds_unique (((innerSL ℝ n).continuous.tendsto y).comp cc) hh
  have center:Tendsto (fun i=>Y i (p i)) (l:Filter ℕ) (𝓝 (surfaceCartesianEquiv y)):=by
    simpa only [Z,Function.comp_def,surfaceCartesian_toEuclidean] using (surfaceCartesianEquiv.continuous.tendsto y).comp cc
  have control:∀ᶠ i in (l:Filter ℕ),0<b i ∧ ∀w:s.carrier,dist (Z i w) (Z i (p i))<R/2→surfaceCurvatureScale (Y i) w≤B:=by
    filter_upwards [bad,bounds] with i f bound
    exact ⟨bp i,fun w near=>bound w ((dist_triangle _ _ _).trans_lt (by linarith only [near,f.1]))⟩
  obtain ⟨Q,rad,zero,chords,original⟩:=chart s l q p b center control
  have q0:coordinateToEuclidean (Q.position 0)=y:=zero ▸ surfaceEuclidean_toCartesian y
  have planar:=Q.a_genuine_planar_germ_at_one_of_its_values_fills_the_whole_disk bp n h (mem_ball_self Q.positive) (q0 ▸ flat y level)
  have lower(u:ℂ)(hu:u∈closedBall (0:ℂ) δ)(v:ℂ)(hv:v∈closedBall (0:ℂ) δ):c*dist u v≤dist (coordinateToEuclidean (Q.position u)) (coordinateToEuclidean (Q.position v)):=by
    exact (show c*dist u v=μ⁻¹*(dist u v/4) by dsimp only [c];ring).trans_le (chords u hu v hv).1
  have sections:=Q.a_flat_limit_disk_with_uniform_chords_has_eventual_true_projected_material_sections_of_exact_radius_and_vanishing_height bp un dp (rad ▸ dr) cp planar lower ε ep
  obtain ⟨i,f,⟨anchor,_⟩,g⟩:=(bad.and (original.and sections)).exists
  exact f.2.2 (by simpa only [anchor] using g)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_low_original_seed_under_a_whole_plane_of_flat_translated_germs_has_one_uniform_projected_disk_with_any_fixed_height_tolerance
