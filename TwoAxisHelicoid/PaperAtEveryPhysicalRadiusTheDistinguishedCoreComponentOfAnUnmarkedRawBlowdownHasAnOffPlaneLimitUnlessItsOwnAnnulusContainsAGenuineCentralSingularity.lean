import TwoAxisHelicoid.PaperTheSameDistinguishedCoreComponentCarriesTheNormalTiltWhenItsOwnHeightBandIsThin
import TwoAxisHelicoid.PaperSomeOriginalScaleSequenceForcesANonzeroSingularityOrDifferentRegularNormalLinesInEveryFurtherBlowdown
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- In the distinguished component of the ball of radius four there are original
material samples reaching a nonzero limiting height, unless that very component
accumulates at a genuine central-plane singularity on the controlled annulus. -/
theorem at_each_prescribed_radius_the_same_core_component_of_an_unmarked_blowdown_has_an_off_plane_limit_unless_its_equatorial_annulus_contains_a_singularity
    (s:PaperSurface)(core:s.carrier){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)
    (sh:Tendsto a atTop (𝓝 0)){S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (reg:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {n:E3}(flat:IsFlatBlowdownPlane A n 0){R:ℝ}(rp:0<R):
    let X:=coordinateToEuclidean ∘ s.position
    let Y:=fun i (q:s.carrier)=>a i • X q
    ∃x∈L,‖x‖≤4*R ∧ ∃p:ℕ→s.carrier,
      (∀ᶠ i in (l:Filter ℕ),p i∈connectedComponentIn ((Y i) ⁻¹' ball 0 (4*R)) core) ∧
      Tendsto (fun i=>Y i (p i)) (l:Filter ℕ) (𝓝 x) ∧
      (inner ℝ x n≠0 ∨ (x∈S ∧ R/2≤‖x‖ ∧ ‖x‖≤2*R)):=by
  classical
  intro X Y
  let V:=fun i=>connectedComponentIn ((Y i) ⁻¹' ball 0 (4*R)) core
  obtain ⟨N,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  obtain ⟨_,nu,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  obtain ⟨b,bp,tilt⟩:=on_every_late_flat_core_scale_a_point_of_that_same_core_component_has_a_normal_far_from_the_plane_normal s core normal flat.1
  let high:=fun i (q:s.carrier)=>R/8≤|inner ℝ (Y i q) n|
  let low:=fun i (q:s.carrier)=>R/2≤‖Y i q‖ ∧ ‖Y i q‖≤2*R ∧ |inner ℝ n (N (X q))|≤1/2
  let Z:=fun i (q:s.carrier)=>(a i/R) • X q
  have scale(i)(q:s.carrier):Z i q=R⁻¹ • Y i q:=by change (a i/R) • X q=R⁻¹ • (a i • X q);rw [smul_smul,div_eq_inv_mul]
  have size(i)(q:s.carrier):‖Z i q‖=‖Y i q‖/R:=by rw [scale,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr rp.le),div_eq_inv_mul]
  have cc(i):(Z i) ⁻¹' ball 0 4=(Y i) ⁻¹' ball 0 (4*R):=by
    ext q
    change Z i q∈ball 0 4 ↔ Y i q∈ball 0 (4*R)
    rw [mem_ball_zero_iff,mem_ball_zero_iff,size,div_lt_iff₀ rp]
  have shr:Tendsto (fun i=>a i/R) (l:Filter ℕ) (𝓝 0):=by simpa only [zero_div] using (sh.mono_left finer).div_const R
  have available:∀ᶠ i in (l:Filter ℕ),∃q∈V i,high i q ∨ low i q:=by
    filter_upwards [shr.eventually_lt_const bp] with i small
    by_cases some:∃q∈V i,high i q
    · obtain ⟨q,qv,hi⟩:=some;exact ⟨q,qv,Or.inl hi⟩
    have hl(q:s.carrier)(qv:q∈connectedComponentIn ((Z i) ⁻¹' ball 0 4) core):|inner ℝ (Z i q) n|<1/8:=by
      rw [cc] at qv
      have little:|inner ℝ (Y i q) n|<R/8:=lt_of_not_ge (fun h=>some ⟨q,qv,h⟩)
      rw [scale,real_inner_smul_left,abs_mul,abs_of_nonneg (inv_nonneg.mpr rp.le),←div_eq_inv_mul,div_lt_iff₀ rp]
      linarith only [little]
    obtain ⟨q,qv,lo,hi,angle⟩:=tilt (a i/R) (div_pos (A.positive i) rp) small hl
    change q∈connectedComponentIn ((Z i) ⁻¹' ball 0 4) core at qv
    change 1/2≤‖Z i q‖ at lo
    change ‖Z i q‖≤2 at hi
    rw [cc] at qv
    rw [size,le_div_iff₀ rp] at lo
    rw [size,div_le_iff₀ rp] at hi
    exact ⟨q,qv,Or.inr ⟨by linarith only [lo],hi,angle⟩⟩
  let p:=fun i=>if h:∃q∈V i,high i q ∨ low i q then h.choose else core
  have row:∀ᶠ i in (l:Filter ℕ),p i∈V i ∧ (high i (p i) ∨ low i (p i)):=by
    filter_upwards [available] with i h;simpa only [p,h,↓reduceDIte] using h.choose_spec
  have bd:∀ᶠ i in (l:Filter ℕ),Y i (p i)∈closedBall 0 (4*R):=row.mono fun i h=>ball_subset_closedBall (connectedComponentIn_subset ((Y i) ⁻¹' ball 0 (4*R)) core h.1)
  obtain ⟨x,xb,cv⟩:=(isCompact_closedBall (0:E3) (4*R)).ultrafilter_le_nhds' (l.map (fun i=>Y i (p i))) bd
  have lim:Tendsto (fun i=>Y i (p i)) (l:Filter ℕ) (𝓝 x):=cv
  have xl:x∈L:=by
    by_contra miss
    obtain ⟨W,nb,none⟩:=outside x miss
    have near:∀ᶠ i in (l:Filter ℕ),Y i (p i)∈W:=lim nb
    obtain ⟨i,inside,avoid⟩:=(near.and (none.filter_mono finer)).exists
    exact avoid _ inside
  refine ⟨x,xl,mem_closedBall_zero_iff.mp xb,p,row.mono (fun _ h=>h.1),lim,?_⟩
  by_cases off:inner ℝ x n≠0
  · exact Or.inl off
  right
  have atplane:inner ℝ x n=0:=not_not.mp off
  have hh:=((lim.inner (𝕜:=ℝ) (tendsto_const_nhds (x:=n))).abs)
  rw [atplane,abs_zero] at hh
  have tiltrow:∀ᶠ i in (l:Filter ℕ),low i (p i):=by
    filter_upwards [row,hh.eventually_lt_const (by positivity:(0:ℝ)<R/8)] with i h small
    exact h.2.resolve_left (not_le.mpr small)
  refine ⟨?_,ge_of_tendsto lim.norm (tiltrow.mono fun _ h=>h.1),le_of_tendsto lim.norm (tiltrow.mono fun _ h=>h.2.1)⟩
  by_contra regular
  let hx:x∈L\S:=⟨xl,regular⟩
  have sign:=A.given_normal_eq_chart_sign hx flat.1 (flat.2.2.2 x hx atplane x (A.mem_leaf_self x))
  obtain ⟨σ,sg,approx⟩:=regular_seq_unit_normal_tendsto nu orth A finer reg hits outside hx (p:=p) lim
  let m:=euclideanUnitChartNormal (A.patches x hx).position 0
  change n=m ∨ n= -m at sign
  change Tendsto (fun i=>N (X (p i))) (l:Filter ℕ) (𝓝 (σ • m)) at approx
  have eq:σ • m=n ∨ σ • m= -n:=by rcases sg with h|h <;> rcases sign with e|e <;> simp [h,e]
  have cap:=le_of_tendsto (((tendsto_const_nhds (x:=n)).inner (𝕜:=ℝ) approx).abs) (tiltrow.mono fun _ h=>h.2.2)
  rcases eq with z|z <;> norm_num [z,flat.1] at cap
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.at_each_prescribed_radius_the_same_core_component_of_an_unmarked_blowdown_has_an_off_plane_limit_unless_its_equatorial_annulus_contains_a_singularity

