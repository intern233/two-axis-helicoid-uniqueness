import TwoAxisHelicoid.PaperOriginalCoreOrOneSidedCentralBlowdown
import TwoAxisHelicoid.PaperAllLeavesThatReachPositiveHalfspaceAreHorizontal
import TwoAxisHelicoid.PaperPlaneHasPointAwayFromRawSingularities
import TwoAxisHelicoid.PaperSingleFlatLeafPlaneExtension
import TwoAxisHelicoid.TwoAxisSlabFoliationOfFlatPlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace
/-- Genuine raw blowdown produced at the secondary central scale. -/
structure OneSidedCentralRawBlowdown (s:PaperSurface)(a:ℕ→ℝ)(n:E3) where
  P:Set E3
  L:Set E3
  l:Ultrafilter ℕ
  atlas:BlowdownRegularAtlas s a l P L
  finer:(l:Filter ℕ)≤atTop
  origin:(0:E3)∈P
  pClosed:IsClosed P
  lClosed:IsClosed L
  inside:P⊆L
  singular:∀x∈P,∀U∈𝓝 x,∀C:ℝ,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈U ∧
    C<surfaceCurvatureScale (fun w=>a i • s.position w) q
  regular:∀x∉P,∃U∈𝓝 x,∃C:ℝ,∀ᶠ i in atTop,∀q:s.carrier,a i • coordinateToEuclidean (s.position q)∈U→
    surfaceCurvatureScale (fun w=>a i • s.position w) q≤C
  hits:∀x∈L,∀U∈𝓝 x,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈U
  outside:∀x∉L,∃U∈𝓝 x,∀ᶠ i in atTop,∀q:s.carrier,a i • coordinateToEuclidean (s.position q)∉U
  positiveHeightCollapse:∀B ε:ℝ,0<ε→∀ᶠ i:ℕ in atTop,∀p q:s.carrier,let Y:=fun w=>a i • coordinateToEuclidean (s.position w)
    q∈connectedComponentIn (Y ⁻¹' ball 0 B) p→|max (inner ℝ (Y q) n) 0-max (inner ℝ (Y p) n) 0|<ε
  negative:∀x∈P,inner ℝ x n≤0
  flat:IsFlatBlowdownPlane atlas n 0
  openSide:∀x∈L,0 < inner ℝ x n→atlas.leaf x={y:E3|inner ℝ y n=inner ℝ x n}

theorem extract_one_sided_central_raw_blowdown (s:PaperSurface)(core:s.carrier)
    (b:ℕ→ℝ)(bp:∀k,0<b k)(shr:Tendsto b atTop (𝓝 0)){n:E3}(un:‖n‖=1):
    let X:=coordinateToEuclidean ∘ s.position
    (∀A ε:ℝ,0<ε→∀ᶠ k:ℕ in atTop,∀p q:s.carrier,let Y:=fun w=>b k • X w
      q∈connectedComponentIn (Y ⁻¹' ball 0 A) p→|max (inner ℝ (Y q) n) 0-max (inner ℝ (Y p) n) 0|<ε)→
    (∀x:E3,inner ℝ x n=0→∀A ρ:ℝ,0<ρ→∀ᶠ k:ℕ in atTop,let Y:=fun w=>b k • X w
      ∃q:s.carrier,dist (Y q) x<ρ ∧ q∉connectedComponentIn (Y ⁻¹' ball 0 A) core)→
    (∀A δ η:ℝ,0<A→0<δ→0<η→∀ᶠ i:ℕ in atTop,∀q:s.carrier,
      ‖b i • X q‖<A→δ≤ inner ℝ (b i • X q) n→surfaceCurvatureScale (fun w=>b i • s.position w) q<η)→
    ∃f:ℕ→ℕ,StrictMono f ∧ Nonempty (OneSidedCentralRawBlowdown s (b ∘ f) n):=by
  intro X collapse central cap
  obtain ⟨f,P,L,l,inc,pc,lc,origin,inside,fine,sing,reg,hits,outside,⟨A⟩,dim⟩:=paper_raw_blowdown_singular_dimension s b bp shr
  have negative(x:E3)(hx:x∈P):inner ℝ x n≤0:=by
    by_contra! high
    let δ:=inner ℝ x n/2
    have dp:0<δ:=half_pos high
    let U:=ball (0:E3) (‖x‖+1) ∩ {w|δ < inner ℝ w n}
    have nb:U∈𝓝 x:=inter_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by linarith)))
      ((isOpen_lt continuous_const (continuous_id.inner continuous_const)).mem_nhds (show δ < inner ℝ x n from half_lt_self high))
    obtain ⟨i,low,q,inq,large⟩:=((inc.tendsto_atTop.eventually (cap (‖x‖+1) δ 1 (by positivity) dp zero_lt_one)).and (sing x hx U nb 1)).exists
    exact large.not_ge (low q (mem_ball_zero_iff.mp inq.1) inq.2.le).le
  have pl(x:E3)(eq:inner ℝ x n=0):x∈L:=by
    by_contra out
    obtain ⟨U,nb,away⟩:=outside x out
    obtain ⟨ρ,rp,sub⟩:=Metric.mem_nhds_iff.mp nb
    obtain ⟨i,avoid,q,near,_⟩:=(away.and (inc.tendsto_atTop.eventually (central x eq 1 ρ rp))).exists
    exact avoid q (sub near)
  have horiz:=A.horizontal_leaf_of_collapsed_nonnegative_height fine n
    (fun r ε ep=>inc.tendsto_atTop.eventually (collapse r ε ep))
  obtain ⟨u,uh,us⟩:=physical_affine_plane_has_point_off_one_dimensional_set dim un 0
  have uv:inner ℝ u n=0:=(real_inner_comm _ _).trans uh
  have flat:IsFlatBlowdownPlane A n 0:=⟨un,fun x eq=>pl x eq,⟨u,⟨pl u uv,us⟩,uv⟩,
    fun x xr eq y hy=>(horiz x xr eq.ge y hy).2⟩
  refine ⟨f,inc,⟨⟨P,L,l,A,fine,origin,pc,lc,inside,sing,reg,hits,outside,
    (fun B ε ep=>inc.tendsto_atTop.eventually (collapse B ε ep)),negative,flat,?_⟩⟩⟩
  intro x xl above
  have xr:x∈L\P:=⟨xl,fun pin=>above.not_ge (negative x pin)⟩
  let K:Set E3:={y|inner ℝ y n=inner ℝ x n}
  have cv:Convex ℝ K:=by
    intro y hy z hz a b _ _ sum
    change inner ℝ (a • y+b • z) n=inner ℝ x n
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,show inner ℝ y n=inner ℝ x n from hy,
      show inner ℝ z n=inner ℝ x n from hz,←add_mul,sum,one_mul]
  have sep:Disjoint K P:=Set.disjoint_left.mpr (fun y hy py=>above.not_ge ((show inner ℝ y n=inner ℝ x n from hy) ▸ negative y py))
  have eq:K\P=K:=Subset.antisymm sdiff_subset (fun y hy=>⟨hy,fun py=>Set.disjoint_left.mp sep hy py⟩)
  exact (raw_single_flat_leaf_fills_plane_of_preconnected fine A reg hits outside xr un
    (fun y hy=>(horiz x xr above.le y hy).2) (eq ▸ cv.isPreconnected)).trans eq
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.extract_one_sided_central_raw_blowdown
