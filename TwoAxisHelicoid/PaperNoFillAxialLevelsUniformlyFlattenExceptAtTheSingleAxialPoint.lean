import TwoAxisHelicoid.PaperFlatRegularPointsControlAllNearbyBlowdownLeaves
import TwoAxisHelicoid.PaperCompactAndOuterNormalBoundsGiveUniformFaceControl
import TwoAxisHelicoid.PaperUnconditionalOriginalTwoAxisEquatorialEstimates
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- In any one raw atlas of an original two-axis nonfillable end,
the whole unbounded region close to each physical flat level is uniformly
flat outside an arbitrary ball at its one possible axial singularity. -/
theorem two_axis_raw_flat_levels_have_uniform_normals_on_the_entire_punctured_plane
    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    {M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {CS:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N CS)
    (no:letI:=CS
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    {m:E3}{c:ℝ}(flat:IsFlatBlowdownPlane A m c)
    (conf:∀x∈S,x=inner ℝ x m • m):
    ∀ε ρ:ℝ,0<ε→0<ρ→∃η>0,∀x:E3,∀hx:x∈L\S,ρ≤dist x (c • m)→|inner ℝ x m-c|≤η→
      let n:=euclideanUnitChartNormal (A.patches x hx).position 0
      ‖n-m‖<ε ∨ ‖n+m‖<ε:=by
  classical
  obtain ⟨k,_,every⟩:=two_axes_no_fill_one_coordinate_plane_for_every_raw_blowdown s hs normal hS no horizontal vertical
  let m₀:E3:=EuclideanSpace.single k 1
  have sc:HasRegularCentralBlowdownEquator s m₀:=by
    intro f pos sh
    obtain ⟨ψ,P,D,v,inc,_,_,_,_,fin,bl,reg,ht,out,⟨C⟩,_⟩:=paper_raw_blowdown_regular_atlas s f pos sh
    have sh':=sh.comp inc.tendsto_atTop
    have fp:=(every (f ∘ ψ) sh' fin C bl reg ht out).1
    exact ⟨ψ,P,D,v,C,inc,fin,reg,ht,out,fp,two_axis_no_fill_every_flat_central_plane_regular_away_from_zero s hs normal hS no horizontal vertical fin sh' C bl reg ht out fp⟩
  have sign:m=m₀ ∨ m= -m₀:=(every a shrinks finer A blowup regular hits outside).2 _ _ flat
  obtain ⟨_,unit,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  let X:=coordinateToEuclidean ∘ s.position
  have normOn:IsGeometricUnitNormalField s.image N:=hs ▸ normal
  have cone(ε:ℝ)(ep:0<ε):∃δ>0,∃R>0,∀q:s.carrier,R≤‖X q‖ →
      |inner ℝ (X q) m|<δ*‖X q‖ → ‖N (X q)-m‖<ε ∨ ‖N (X q)+m‖<ε:=by
    obtain ⟨δ,dp,R,rp,con⟩:=regular_equator_on_all_scales_gives_original_normal_and_curvature_cone s unit orth sc ep
    refine ⟨δ,dp,R,rp,?_⟩
    intro q far angle
    have nz:=rp.trans_le far
    have base:|inner ℝ (X q) m₀|<δ*‖X q‖:=by rcases sign with eq|eq;simpa only [eq] using angle;simpa only [eq,inner_neg_right,abs_neg] using angle
    have normalized:|inner ℝ (‖X q‖⁻¹ • X q) m₀|<δ:=by
      rw [real_inner_smul_left,abs_mul,abs_inv,abs_of_nonneg (norm_nonneg _),←div_eq_inv_mul,div_lt_iff₀ nz]
      exact base
    have close:= (con q far normalized).2
    rcases sign with eq|eq
    · rw [eq];exact close
    · rw [eq,sub_neg_eq_add,←sub_eq_add_neg];exact close.symm
  have outer:=original_equatorial_normal_cones_pass_to_every_actual_regular_blowdown_point s normOn cone shrinks finer A
  let tilt (y:E3):ℝ:=if hy:y∈L\S then
    let n:=euclideanUnitChartNormal (A.patches y hy).position 0
    min ‖n-m‖ ‖n+m‖ else 0
  have far(ε:ℝ)(ep:0<ε):∃δ>0,∀y∈L\S,|inner ℝ y m|<δ*‖y‖ → tilt y<ε:=by
    obtain ⟨δ,dp,con⟩:=outer ε ep
    refine ⟨δ,dp,fun y hy ang=>?_⟩
    simpa only [tilt,dite_eq_left hy,min_lt_iff] using con y hy ang
  have loc(y:E3)(_yl:y∈L)(ne:y≠c • m)(lev:inner ℝ y m=c)(ε:ℝ)(ep:0<ε):
      ∃r>0,∀z∈L\S,dist z y<r→tilt z<ε:=by
    have free:y∉S:=by intro ys;exact ne (lev ▸ conf y ys)
    obtain ⟨r,rp,bound⟩:=regular_flat_point_controls_all_neighboring_leaf_normals s normOn finer A regular hits outside flat free lev ε ep
    refine ⟨r,rp,fun z hz close=>?_⟩
    simpa only [tilt,dite_eq_left hz,min_lt_iff] using bound z hz close
  intro ε ρ ep rp
  obtain ⟨η,pη,control⟩:=compact_and_outer_cone_flatness_give_global_punctured_slab_flatness A.closedL m c tilt far loc ε ρ ep rp
  refine ⟨η,pη,fun x hx out close=>?_⟩
  simpa only [tilt,dite_eq_left hx,min_lt_iff] using control x hx out close
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.two_axis_raw_flat_levels_have_uniform_normals_on_the_entire_punctured_plane
