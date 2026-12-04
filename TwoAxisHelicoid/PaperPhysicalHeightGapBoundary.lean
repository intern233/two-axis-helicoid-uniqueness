import TwoAxisHelicoid.PaperConnectedPhysicalHeightGap
import TwoAxisHelicoid.PaperNonhorizontalPrimaryLeafIsGeometricallyNonflat
import TwoAxisHelicoid.PaperOneSidedLeafPlaneAccumulation
import TwoAxisHelicoid.PaperSingleHalfspaceNonzeroAccumulation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace ContDiff Manifold
theorem closed_set_contains_entire_plane_of_punctured_plane {n:E3} {t:ℝ} {P K:Set E3}
    (iso:P⊆{0}) (closed:IsClosed K) {y:E3} (yn:y≠0) (level:inner ℝ y n=t)
    (contains:({z:E3 | inner ℝ z n=t}\P)⊆K):{z:E3|inner ℝ z n=t}⊆K:=by
  intro z hz
  by_cases zp:z∈P
  · have zz:z=0:=iso zp
    subst z
    have t0:t=0:=by change inner ℝ (0:E3) n=t at hz;simpa only [inner_zero_left] using hz.symm
    have cv:Tendsto (fun i:ℕ=>(1/((i:ℝ)+1)) • y) atTop (𝓝 0):=by simpa only [zero_smul] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).smul_const y
    apply closed.mem_of_tendsto cv
    refine Eventually.of_forall (fun i=>contains ⟨?_,?_⟩)
    · change inner ℝ (_ • y) n=t
      rw [real_inner_smul_left,level,t0,mul_zero]
    · intro bad
      apply smul_ne_zero (show (1/((i:ℝ)+1))≠0 by positivity) yn
      exact iso bad
  · exact contains ⟨hz,zp⟩

theorem BlowdownRegularAtlas.nonhorizontal_leaf_accumulates_on_an_adjacent_concentration_plane
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {P L:Set E3} (A:BlowdownRegularAtlas s a l P L)
    (finer:(l:Filter ℕ)≤atTop) (iso:P⊆{0})
    (regular:∀x∉P,∃V∈𝓝 x,∃B:ℝ,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ j in atTop,∃p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    {N:s.carrier→E3} (nc:Continuous N) (uN:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {n:E3} (un:‖n‖=1) {T:Set ℝ} (zero:0∈T)
    (area:areaConcentrationSet (s.rescaledPhysicalArea a) (l:Filter ℕ)={y:E3|inner ℝ y n∈T})
    (planes:∀y:E3,inner ℝ y n∈T→y∉P→A.leaf y={z:E3|inner ℝ z n=inner ℝ y n}\P)
    (doubles:∀y,HasDoubleNormalSheets s N a l P L y→A.leaf y={z:E3|inner ℝ z n=inner ℝ y n}\P)
    {x:E3}(xr:x∈L\P) (np:A.leaf x≠{z:E3|inner ℝ z n=inner ℝ x n}\P):
    (∀y∈A.leaf x,inner ℝ y n∉T) ∧ ∃t∈T,
      ({z:E3|inner ℝ z n=t}⊆closure (A.leaf x)) ∧
      ((∀y∈A.leaf x,t < inner ℝ y n) ∨ (∀y∈A.leaf x,inner ℝ y n<t)) ∧
      ∀b∈Ioo (min (inner ℝ x n) t) (max (inner ℝ x n) t),b∉T ∧ ∃y∈A.leaf x,inner ℝ y n=b:=by
  let h:=fun y:E3=>inner ℝ y n
  have cont:Continuous h:=continuous_id.inner continuous_const
  have xy:=A.mem_leaf_self x
  have different(y:E3)(hy:y∈A.leaf x):A.leaf y≠{z:E3|inner ℝ z n=inner ℝ y n}\P:=by
    intro py
    rcases A.leaf_eq_or_disjoint x y with same|dis
    · have eq:inner ℝ x n=inner ℝ y n:=((Set.ext_iff.mp (same.trans py) x).mp xy).1
      exact np (by rw [eq];exact same.trans py)
    · exact disjoint_left.mp dis hy (A.mem_leaf_self y)
  have avoids(y:E3)(hy:y∈A.leaf x):h y∉T:=fun ht=>different y hy (planes y ht (A.leaf_subset_regular xr hy).2)
  have single(y:E3)(hy:y∈A.leaf x):¬HasDoubleNormalSheets s N a l P L y:=fun d=>different y hy (doubles y d)
  have centers(y:E3)(hy:inner ℝ y n=0)(out:y∉P):A.leaf y={z:E3|inner ℝ z n=0}\P:=by
    simpa only [hy] using planes y (hy.symm ▸ zero) out
  have curved:=A.geometrically_nonflat_of_nonhorizontal_leaf finer iso regular hits outside un centers xr np
  have cn:=(A.leaf_isConnected x).isPreconnected
  have orient(t:ℝ)(ht:t∈T): (∀y∈A.leaf x,t<h y) ∨ (∀y∈A.leaf x,h y<t):=
    continuous_connected_set_avoiding_height_lies_on_one_side cn cont xy (fun y hy eq=>avoids y hy (eq.symm ▸ ht))
  have no0:(0:E3)∉A.leaf x:=fun mem=>avoids 0 mem (by simpa only [h,inner_zero_left] using zero)
  have near:∃y:E3,y∈closure (A.leaf x) ∧ y≠0 ∧ y∉A.leaf x:=by
    rcases orient 0 zero with plus|minus
    · exact A.nonflat_single_halfspace_leaf_has_nonzero_accumulation finer xr (fun q h=>regular q h.2) hits N nc uN orth single n un no0
        (fun z hz=>(plus z hz).le) curved
    · exact A.nonflat_single_halfspace_leaf_has_nonzero_accumulation finer xr (fun q h=>regular q h.2) hits N nc uN orth single (-n) (by rwa [norm_neg]) no0
        (fun z hz=>by rw [inner_neg_right];exact neg_nonneg.mpr (minus z hz).le) curved
  obtain ⟨y,cy,yn,external⟩:=near
  have out:y∉P:=fun h=>yn (iso h)
  have mass:y∈areaConcentrationSet (s.rescaledPhysicalArea a) (l:Filter ℕ):=by
    by_contra missing
    exact external (A.closure_of_regular_leaf_outside_concentration finer regular hits outside xr cy out missing)
  have ht:h y∈T:=by rwa [area] at mass
  have side:=orient (h y) ht
  have hidden:({z:E3|inner ℝ z n=h y}\P)⊆closure (A.leaf x):=by
    have count:P.Countable:=(countable_singleton (0:E3)).mono iso
    rcases side with pos|neg
    · exact A.one_sided_leaf_closure_contains_supporting_plane finer regular hits outside xr un (fun v hv=>(pos v hv).le)
         (count.mono inter_subset_right) ⟨y,cy,out,rfl⟩
    · have up(v:E3)(hv:v∈A.leaf x): -(h y) ≤ inner ℝ v (-n):=by rw [inner_neg_right];exact neg_le_neg (neg v hv).le
      have full:=A.one_sided_leaf_closure_contains_supporting_plane finer regular hits outside xr (n:=-n) (by rwa [norm_neg]) up
         (count.mono inter_subset_right) ⟨y,cy,out,by rw [inner_neg_right]⟩
      simpa only [inner_neg_right,neg_inj] using full
  refine ⟨avoids,h y,ht,closed_set_contains_entire_plane_of_punctured_plane iso isClosed_closure yn rfl hidden,side,?_⟩
  intro b hb
  obtain ⟨v,hv,eq⟩:=continuous_connected_set_hits_all_heights_up_to_spatial_boundary cn cont xy cy hb
  exact ⟨eq ▸ avoids v hv,v,hv,eq⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.nonhorizontal_leaf_accumulates_on_an_adjacent_concentration_plane
