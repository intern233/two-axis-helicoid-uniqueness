import TwoAxisHelicoid.PaperPatchAffineEquationContinues
import TwoAxisHelicoid.PaperRadiallyTangentMinimalPatchPlanar
import TwoAxisHelicoid.PaperCoverChartNormalAtCenter
import TwoAxisHelicoid.ChartSecondFundamentalWeingarten

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Matrix Manifold InnerProductSpace
open scoped Topology RealInnerProductSpace Manifold ContDiff

/-- Radial tangency at each nonzero physical position in a leaf forces that entire leaf into the plane through the origin that is orthogonal to its actual patch normal at the marked nonzero point. The intrinsic and physical normal lines are compared at every patch point. -/
theorem BlowdownRegularAtlas.radially_tangent_leaf_in_marked_plane
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    {x:E3} (reg:x∈L \ S) (p:IntrinsicBlowdownLeaf A x) (nz:p.position≠0)
    (radial:∀ (y:E3) (hy:y∈A.leaf x),y≠0 → inner ℝ y (euclideanUnitChartNormal (A.patches y (A.leaf_subset_regular reg hy)).position 0)=0):
    let n:=harmonicChartNormal (A.patches p.position (A.leaf_subset_regular reg p.mem_leaf)).position 0
    n ⬝ᵥ n=1 ∧ ∀ y∈A.leaf x,n ⬝ᵥ WithLp.ofLp y=0 := by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_isManifold reg
  let P:=A.patches p.position (A.leaf_subset_regular reg p.mem_leaf)
  let e:=chartAt ℂ p
  let F:=fun w:ℂ=>e.symm w
  let W:=IntrinsicBlowdownLeaf.cartesian A ∘ F
  obtain ⟨d,dp,dr,src,center,tar,coord⟩:=Classical.choose_spec (A.intrinsicLeaf_chart_at reg p)
  change p∈e.source at src
  change e p=0 at center
  change e.target=ball (0:ℂ) d at tar
  change ∀ w∈ball (0:ℂ) d,(e.symm w).position=coordinateToEuclidean (P.position w) at coord
  have target:e∈IsManifold.maximalAtlas 𝓘(ℝ,ℂ) ∞ (IntrinsicBlowdownLeaf A x):=
    IsManifold.subset_maximalAtlas (chart_mem_atlas ℂ p)
  have mark (w:ℂ) (hw:w∈ball 0 d):W w=P.position w:=congrArg WithLp.ofLp (coord w hw)
  have nonzero:∀ᶠ w in 𝓝 (0:ℂ),coordinateToEuclidean (P.position w)≠0:=by
    have pt:coordinateToEuclidean (P.position 0)≠0:=by rw [P.center];exact nz
    exact (coordinateToEuclidean.continuous.continuousAt.comp (P.analytic 0 (mem_ball_self (by norm_num))).continuousAt).tendsto.eventually (isOpen_ne.mem_nhds pt)
  have cond:∀ᶠ w in 𝓝 (0:ℂ),harmonicChartNormal P.position w ⬝ᵥ P.position w=0:=by
    filter_upwards [ball_mem_nhds (0:ℂ) dp,nonzero] with w hw nw
    have sm:=contMDiffAt_symm_of_mem_maximalAtlas target (show w∈e.target from tar ▸ hw)
    have small:=ball_subset_ball dr hw
    have germ:W=ᶠ[𝓝 w] P.position:=Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) mark
    have df:fderiv ℝ W w=fderiv ℝ P.position w:=germ.fderiv_eq
    have rx:Injective (fderiv ℝ W w):=by rw [df]; exact P.regular w small
    have sign:=A.cover_chart_normal_at_center reg F w sm rx
    have normal:euclideanUnitChartNormal W w=coordinateToEuclidean (harmonicChartNormal P.position w):=by
      rw [euclidean_chart_normal_eq_unitCross,df]
      exact congrArg coordinateToEuclidean (harmonicChartNormal_data (P.analytic w small) (P.conformal w small) (P.regular w small)).2.2.2.2.1.symm
    have zero:=radial (F w).position (F w).mem_leaf (fun eq=>nw ((coord w hw).symm.trans eq))
    have tilt:inner ℝ (F w).position (euclideanUnitChartNormal W w)=0:=by
      rcases sign with s|s
      · rw [s];exact zero
      · rw [s,inner_neg_right,zero,neg_zero]
    rw [normal,show (F w).position=coordinateToEuclidean (P.position w) from coord w hw,coordinate_euclidean_inner] at tilt
    exact (dotProduct_comm _ _).trans tilt
  obtain ⟨r,rp,_,pl⟩:=radially_tangent_actual_blowdown_patch_is_planar P nz cond
  have zO:(0:ℂ)∈ball (0:ℂ) (1/4096):=mem_ball_self (by norm_num)
  obtain ⟨_,_,_,_,_,unit,_,_⟩:=harmonicChartNormal_data (P.analytic 0 zO) (P.conformal 0 zO) (P.regular 0 zO)
  exact ⟨unit,A.leaf_affine_equation_of_actual_patch_disk reg p _ 0 rp pl⟩

/-- A regular leaf contains a nonzero spatial point even if its chosen marking is at the origin. -/
theorem BlowdownRegularAtlas.regular_leaf_contains_nonzero_position
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    {x:E3} (reg:x∈L \ S):∃ p:IntrinsicBlowdownLeaf A x,p.position≠0 := by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  by_contra! allzero
  let p:IntrinsicBlowdownLeaf A x:=⟨x,A.mem_leaf_self x⟩
  let e:=chartAt ℂ p
  let Y:=IntrinsicBlowdownLeaf.cartesian A (x:=x)
  have eq:Y ∘ e.symm=fun _ : ℂ=>(0:Fin 3→ℝ):=by
    funext w
    exact congrArg WithLp.ofLp (allzero (e.symm w))
  have hi:=(A.intrinsicLeaf_chart_geometry reg e (chart_mem_atlas ℂ p)).2 (e p) (e.map_source (mem_chart_source ℂ p)) |>.2.2
  change Injective (fderiv ℝ (Y ∘ e.symm) (e p)) at hi
  rw [eq,fderiv_const_apply] at hi
  exact (one_ne_zero : (1:ℂ)≠0) (hi (show (0 : ℂ→L[ℝ] (Fin 3→ℝ)) 1=(0 : ℂ→L[ℝ] (Fin 3→ℝ)) 0 by simp))

/-- Entire-leaf planarity through the origin follows from radial tangency at every nonzero regular center. -/
theorem BlowdownRegularAtlas.radially_tangent_leaf_affine_through_origin
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    {x:E3} (reg:x∈L \ S)
    (radial:∀ (y:E3) (hy:y∈A.leaf x),y≠0 → inner ℝ y (euclideanUnitChartNormal (A.patches y (A.leaf_subset_regular reg hy)).position 0)=0):
    ∃ n:E3,‖n‖=1 ∧ (∀ y∈A.leaf x,inner ℝ n y=0) ∧
      ∀ y∈A.leaf x,∀ v∈A.tangentPlane y,inner ℝ (coordinateToEuclidean v) n=0 := by
  obtain ⟨p,nz⟩:=A.regular_leaf_contains_nonzero_position reg
  let m:=harmonicChartNormal (A.patches p.position (A.leaf_subset_regular reg p.mem_leaf)).position 0
  obtain ⟨unit,all⟩:=A.radially_tangent_leaf_in_marked_plane reg p nz radial
  let n:=coordinateToEuclidean m
  have dot (y:E3):inner ℝ n y=m ⬝ᵥ WithLp.ofLp y:=by
    rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct_comm]
    rfl
  have sq:‖n‖^2=1:=by rw [←real_inner_self_eq_norm_sq,dot];exact unit
  have nu:‖n‖=1:=by nlinarith [norm_nonneg n]
  let T:=innerSL ℝ n
  have flat:A.leaf x⊆{y:E3|T y=0}:=fun y hy=>(dot y).trans (all y hy)
  have orth:=A.leaf_tangent_of_constant_height reg T flat
  exact ⟨n,nu,fun y hy=>flat hy,fun y hy v hv=>(real_inner_comm _ _).trans (orth y hy v hv)⟩

end TwoAxisHelicoid.Paper
