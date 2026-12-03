import TwoAxisHelicoid.PaperIsolatedOriginExcludesParallelBlowdownPlanes
import TwoAxisHelicoid.PaperTwoAxisFoliationRigidity
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
noncomputable section

/-- The full translation plane is forced by closedness of the spatial
limit and relative openness of every planar leaf. No closedness of an
individual leaf is assumed: each point along the path is allowed to
use its own local leaf. -/
theorem isolated_axes_plane_limit_contains_third_axis_mark {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ}
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) (iso:S⊆{0})
    (parallel:∀ x∈L \ S,∀ v∈A.tangentPlane x,v 1=0) {x:E3} (xin:x∈L) (off:x 1≠0) :
    coordinateToEuclidean (![0,x 1,0]:Fin 3→ℝ)∈L := by
  let n:=coordinateToEuclidean (![0,1,0]:Fin 3→ℝ)
  have un : ‖n‖=1 := by
    have sq:=norm_coord_sq (![0,1,0]:Fin 3→ℝ)
    change ‖n‖^2=(0:ℝ)^2+1^2+0^2 at sq
    nlinarith [norm_nonneg n]
  have dot (p:E3) : ⟪p,n⟫_ℝ=p 1 := by
    simp [n,PiLp.inner_apply,Fin.sum_univ_three]
  let f:=fun t:ℝ => coordinateToEuclidean (![t*x 0,x 1,t*x 2]:Fin 3→ℝ)
  have cf : Continuous f := by
    apply coordinateToEuclidean.continuous.comp
    apply continuous_pi;intro i;fin_cases i <;> dsimp <;> fun_prop
  have f1 : f 1=x := by apply PiLp.ext;intro i;fin_cases i <;>simp [f]
  have f0 : f 0=coordinateToEuclidean (![0,x 1,0]:Fin 3→ℝ) := by simp [f]
  let E:=f ⁻¹' L
  have closed : IsClosed E := A.closedL.preimage cf
  have openE : IsOpen E := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have reg : f t∈L \ S := ⟨ht,fun ins => off (congrArg (fun y:E3 => y 1) (show f t=0 from iso ins))⟩
    obtain ⟨W,wop,chart⟩:=A.leaf_open_in_plane_of_constant_normal reg un (fun y hy v hv => by
      rw [dot];exact parallel y (A.leaf_subset_regular reg hy) v hv)
    have atw : f t∈W := (show f t∈W ∩ {y:E3|⟪y,n⟫_ℝ=⟪f t,n⟫_ℝ} from chart ▸ A.mem_leaf_self _).1
    filter_upwards [cf.continuousAt (wop.mem_nhds atw)] with u uw
    apply (A.leaf_subset_regular reg ?_).1
    rw [chart]
    exact ⟨uw,by change ⟪f u,n⟫_ℝ=⟪f t,n⟫_ℝ;rw [dot,dot];rfl⟩
  have full : E=univ := IsClopen.eq_univ ⟨closed,openE⟩ ⟨1,show f 1∈L from f1 ▸ xin⟩
  have z : f 0∈L := (show (0:ℝ)∈E from full ▸ mem_univ _)
  rwa [f0] at z

/-- For one raw blowdown, an isolated singularity and a single
constant unoriented tangent plane mark its regular locus are incompatible.
The normal direction, the translated-plane completeness property,
and the number of sheets do not enter as side conditions. -/
theorem raw_isolated_origin_not_single_constant_regular_plane (s:PaperSurface)
    (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position)
    (a:ℕ→ℝ) (shrinks:Tendsto a atTop (𝓝 0)) {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) (iso:S⊆{0})
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ n in atTop,∀ q:s.carrier,
      a n • coordinateToEuclidean (s.position q)∈V →
      surfaceCurvatureScale (fun w => a n • s.position w) q≤B)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ n in atTop,∀ q:s.carrier,
      a n • coordinateToEuclidean (s.position q)∉V)
    (n:E3) (un:‖n‖=1)
    (constant:∀ x∈L \ S,∀ v∈A.tangentPlane x,⟪coordinateToEuclidean v,n⟫_ℝ=0) : False := by
  have inL (x:E3) (every:∀ j,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)=x) : x∈L := by
    by_contra no
    obtain ⟨V,near,missing⟩:=outside x no
    obtain ⟨j,absent⟩:=missing.exists
    obtain ⟨p,eq⟩:=every j
    exact absent p (eq ▸ mem_of_mem_nhds near)
  let u:=coordinateToEuclidean (![1,0,0]:Fin 3→ℝ)
  let v:=coordinateToEuclidean (![0,0,1]:Fin 3→ℝ)
  have uL : u∈L := by
    apply inL u;intro j
    obtain ⟨p,eq⟩:=horizontal (1/a j)
    refine ⟨p,?_⟩;rw [eq];apply PiLp.ext;intro i;fin_cases i
    · change a j*(1/a j)=1;exact mul_div_cancel₀ _ (A.positive j).ne'
    · simp [u]
    · simp [u]
  have vL : v∈L := by
    apply inL v;intro j
    obtain ⟨p,eq⟩:=vertical (1/a j)
    refine ⟨p,?_⟩;rw [eq];apply PiLp.ext;intro i;fin_cases i
    · simp [v]
    · simp [v]
    · change a j*(1/a j)=1;exact mul_div_cancel₀ _ (A.positive j).ne'
  have ur : u∈L \ S := ⟨uL,fun inside => by
    have z : (1:ℝ)=0:=congrArg (fun e:E3=>e 0) (show u=0 from iso inside)
    norm_num at z⟩
  have vr : v∈L \ S := ⟨vL,fun inside => by
    have z : (1:ℝ)=0:=congrArg (fun e:E3=>e 2) (show v=0 from iso inside)
    norm_num at z⟩
  have e1:=constant u ur _ (two_axis_blowdown_horizontal_axis_tangent_in_regular s horizontal A finer regular outside ur)
  have e3:=constant v vr _ (two_axis_blowdown_vertical_axis_tangent_in_regular s vertical A finer regular outside vr)
  have n0 : n 0=0 := by simpa [PiLp.inner_apply,Fin.sum_univ_three,Real.inner_apply,coordinateToEuclidean] using e1
  have n2 : n 2=0 := by simpa [PiLp.inner_apply,Fin.sum_univ_three,Real.inner_apply,coordinateToEuclidean] using e3
  have n1 : n 1≠0 := by
    have sq:=unit_normal_coordinate_sq un
    rw [n0,n2] at sq
    intro zero;rw [zero] at sq;norm_num at sq
  have parallel (x:E3) (reg:x∈L \ S) (w:Fin 3→ℝ) (tan:w∈A.tangentPlane x) : w 1=0 := by
    have h:=constant x reg w tan
    simp [PiLp.inner_apply,Fin.sum_univ_three,n0,n2,coordinateToEuclidean] at h
    exact h.resolve_left n1
  obtain ⟨x,hit,off⟩:=raw_isolated_origin_blowdown_has_off_plane_limit s horizontal vertical a A.positive shrinks S L iso regular outside
  have mark:=isolated_axes_plane_limit_contains_third_axis_mark A iso parallel hit off
  let y:=coordinateToEuclidean (![0,x 1,0]:Fin 3→ℝ)
  have reg : y∈L \ S := ⟨mark,fun ins => off (congrArg (fun p:E3=>p 1) (show y=0 from iso ins))⟩
  exact two_axis_blowdown_no_x2_plane_at_nonzero_regular s horizontal vertical shrinks finer A off reg (parallel y reg)
end
end TwoAxisHelicoid.Paper
