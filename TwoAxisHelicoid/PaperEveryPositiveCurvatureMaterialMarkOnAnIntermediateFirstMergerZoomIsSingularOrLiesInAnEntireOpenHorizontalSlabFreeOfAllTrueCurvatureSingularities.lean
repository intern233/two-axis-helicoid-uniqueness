import TwoAxisHelicoid.PaperNearEveryCompactPortionOfThePuncturedPlaneThroughASecondaryCurvatureSingularityAllOriginalCurvaturesAreUniformlyArbitrarilySmall
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

theorem each_persistent_positive_material_curvature_mark_on_a_true_intermediate_zoom_is_itself_a_singularity_or_its_height_has_an_open_gap_from_all_singular_heights
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (p:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀ᶠ i in (D.l:Filter ℕ),0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0)):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (p i))
    let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let Z:=fun i (q:s.carrier)=>(t i)⁻¹ • (X i q-o i)
    let κ:=fun i=>surfaceCurvatureScale (fun q=>a i • s.position q)
    Tendsto o (D.l:Filter ℕ) (𝓝 w) → ∀(v:ℕ→s.carrier){y:E3},Tendsto (fun i=>Z i (v i)) (D.l:Filter ℕ) (𝓝 y) →
    ∀{e:ℝ},0<e → (∀ᶠ i in (D.l:Filter ℕ),e≤t i*κ i (v i)) →
    y∈S ∨ ∃δ>0,∀x∈S,δ≤|inner ℝ x n-inner ℝ y n| := by
  classical
  intro o S X Z κ ow v y cv e ep low
  by_cases sy:y∈S
  · exact Or.inl sy
  right
  let t':=fun i=>if 0<t i then t i else 1
  have tpos(i:ℕ):0<t' i:=by by_cases pos:0<t i <;> simp [t',pos]
  have same:t'=ᶠ[(D.l:Filter ℕ)] t:=tp.mono fun i pos=>ite_eq_left pos
  have ts:Tendsto t' (D.l:Filter ℕ) (𝓝 0):=tz.congr' same.symm
  let S':=ActualSecondaryCurvatureConcentrations s a t' o (D.l:Filter ℕ)
  have oldNew:S=S':=by
    ext z
    constructor
    · intro old ε pos H
      filter_upwards [old ε pos H,same] with i found eq
      simpa only [eq] using found
    · intro new ε pos H
      filter_upwards [new ε pos H,same] with i found eq
      simpa only [eq] using found
  let h:=fun z:E3=>inner ℝ z n
  obtain ⟨_,_,graph⟩:=the_entire_genuine_curvature_concentration_set_in_every_secondary_zoom_about_a_nonzero_flat_level_of_a_first_merger_is_a_single_proper_closed_lipschitz_graph_over_its_normal_heights
  have closed:IsClosed (h '' S):=(graph D nz wh flat normal tp tz ow).2.2.2.2.2
  have notin:h y∉h '' S:=by
    rintro ⟨x,xs,equal⟩
    have plane:inner ℝ n y=inner ℝ n x:=(real_inner_comm y n).trans (equal.symm.trans (real_inner_comm n x))
    have ne:y≠x:=fun f=>sy (f ▸ xs)
    have xs':x∈S':=by rw [←oldNew];exact xs
    obtain ⟨U,op,sub,test⟩:=every_compact_subset_of_a_true_secondary_singular_plane_away_from_its_singular_point_has_a_neighborhood_with_uniformly_arbitrarily_small_curvature_on_all_original_sheets D nz wh flat normal p tpos ts ow x xs' {y} isCompact_singleton (fun z hz=>by rw [mem_singleton_iff.mp hz];exact ⟨plane,ne⟩) e ep
    have near:=cv.eventually (op.mem_nhds (sub (mem_singleton y)))
    obtain ⟨i,ctrl,mem,high,equalScale⟩:=(test.and (near.and (low.and same))).exists
    have rep:coordinateToEuclidean (centeredCurvatureDilation s.position (p i) (a i/t' i) (v i))=Z i (v i):=by
      dsimp only [Z,X,o,centeredCurvatureDilation]
      rw [equalScale,map_smul,map_sub,←smul_sub,smul_smul,div_eq_inv_mul]
    have small:=ctrl (v i) (rep ▸ mem)
    rw [centeredCurvatureDilation_curvature s.regular_charts s.minimal (p i) (v i) (div_pos (D.marks.positive i) (tpos i))] at small
    have scale:=positive_surface_dilation_curvature s.regular_charts s.minimal (D.marks.positive i) 0 (v i)
    simp only [sub_zero] at scale
    change e≤t i*surfaceCurvatureScale (fun q=>a i • s.position q) (v i) at high
    rw [scale,←equalScale] at high
    apply high.not_gt
    convert small using 1
    field_simp
  obtain ⟨δ,pos,no⟩:=Metric.isOpen_iff.mp closed.isOpen_compl (h y) notin
  exact ⟨δ,pos,fun x xs=>le_of_not_gt (fun small=>(no (show h x∈ball (h y) δ from mem_ball.mpr (by simpa only [Real.dist_eq] using small))) ⟨x,xs,rfl⟩)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_persistent_positive_material_curvature_mark_on_a_true_intermediate_zoom_is_itself_a_singularity_or_its_height_has_an_open_gap_from_all_singular_heights
