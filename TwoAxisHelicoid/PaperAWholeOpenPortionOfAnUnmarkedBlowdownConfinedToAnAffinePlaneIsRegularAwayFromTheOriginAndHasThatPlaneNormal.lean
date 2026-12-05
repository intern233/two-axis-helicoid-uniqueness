import TwoAxisHelicoid.PaperFiniteOriginalRadialTiltWouldCollapseAnEntireUnmarkedBlowdownOntoOnePlaneAndExcludeEveryNonzeroSingularity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- A nonzero point in a spatial neighborhood whose entire support lies in one
affine plane is regular. Every supported point there has that unsigned chart normal. -/
theorem local_affine_planarity_of_actual_support_at_a_nonzero_point_excludes_singularity_and_fixes_its_normal
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {x v:E3}{c:ℝ}(xl:x∈L)(nz:x≠0)(unit:‖v‖=1)
    {U:Set E3}(near:U∈𝓝 x)(plane:∀y∈L,y∈U → inner ℝ y v=c):
    ∃hx:x∈L\S,
      let m:=euclideanUnitChartNormal (A.patches x hx).position 0
      v=m ∨ v= -m:=by
  have lev:=plane x xl (mem_of_mem_nhds near)
  have off:x∉S:=by
    intro sx
    obtain ⟨R,rp,inside⟩:=Metric.mem_nhds_iff.mp near
    obtain ⟨d,dp,_,both⟩:=the_physical_support_and_every_sufficiently_late_original_surface_fill_a_height_interval_in_any_ball_about_a_nonzero_singularity s A.positive sh outside nz (blow x sx) v unit rp
    obtain ⟨y,yl,yr,level⟩:=both d ⟨by linarith,le_rfl⟩
    change inner ℝ (y-x) v=d at level
    rw [inner_sub_left,plane y yl (inside yr),lev,sub_self] at level
    exact dp.ne' level.symm
  let hx:x∈L\S:=⟨xl,off⟩
  refine ⟨hx,A.given_normal_eq_chart_sign hx unit ?_⟩
  let P:=A.patches x hx
  have zero:(0:ℂ)∈ball 0 (1/4096):=mem_ball_self (by norm_num)
  have cz:ContinuousAt (coordinateToEuclidean ∘ P.position) 0:=coordinateToEuclidean.continuous.continuousAt.comp (P.analytic 0 zero).continuousAt
  have around:∀ᶠ z in 𝓝 (0:ℂ),coordinateToEuclidean (P.position z)∈U:=cz (by change U∈𝓝 (coordinateToEuclidean (P.position 0));rw [P.center];exact near)
  let H: (Fin 3→ℝ)→L[ℝ]ℝ:=(innerSL ℝ v).comp coordinateToEuclidean
  have germ:H ∘ P.position=ᶠ[𝓝 0] fun _=>c:=by
    filter_upwards [around,ball_mem_nhds (0:ℂ) (by norm_num:0<(1:ℝ)/4096)] with z zu zd
    exact (real_inner_comm _ _).trans (plane _ (P.in_limit z zd) zu)
  have derivative:H.comp (fderiv ℝ P.position 0)=0:=
    (H.hasFDerivAt.comp 0 (P.analytic 0 zero).differentiableAt.hasFDerivAt).fderiv.symm.trans (germ.fderiv_eq.trans (fderiv_const_apply c))
  intro w wt
  rw [←A.tangentPlane_eq_of_patch hx P zero P.center] at wt
  obtain ⟨q,rfl⟩:=wt
  exact (real_inner_comm _ _).trans (DFunLike.congr_fun derivative q)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.local_affine_planarity_of_actual_support_at_a_nonzero_point_excludes_singularity_and_fixes_its_normal
