import TwoAxisHelicoid.PaperArbitraryTwoDiskMorreyWindow
import TwoAxisHelicoid.PaperCompactDistinctRawComponents
import TwoAxisHelicoid.PaperPositiveAnchorBall
import TwoAxisHelicoid.PaperSameFilterPhysicalBoundaryExhaustion

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- If a relatively open and relatively closed portion of the actual support
has another sheet on its strictly positive side within the available anchor
height, raw cuts in compact balls exhausting that halfspace separate the
original approximants on the original ultrafilter. -/
theorem distinct_support_portions_produce_exhausting_physical_separators
    (s:PaperSurface) {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (positive:∀j,0<a j) (shrinks:Tendsto a atTop (𝓝 0)) {L F:Set E3}
    (hits:∀ y∈L,∀ V∈𝓝 y,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ y∉L,∃ V∈𝓝 y,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (sub:F⊆L) (m:E3) (unit:‖m‖=1)
    (closed:∀y,0 < inner ℝ y m → y∈closure F → y∈F)
    (iso:∀y,0 < inner ℝ y m → y∈F → y∉closure (L\F))
    {x z:E3} (xf:x∈F) (zl:z∈L) (zf:z∉F) (margin:dist z x < inner ℝ z m) :
    ∃ (C:Set E3) (Y:ℕ→PhysicalClosedHeightDisk (innerSL ℝ m)) (p:ℕ→cm1OpenDisk 1),
      IsCompact C ∧ C⊆{v:E3|0 < inner ℝ v m} ∧ (∀j,(Y j).X (p j)∈C) ∧
      (∀ᶠ j in (l:Filter ℕ),∀w∈cm1OpenDisk 1,(Y j).X w∉range (fun q:s.carrier=>a j • coordinateToEuclidean (s.position q))) ∧
      ∀E:Set E3,IsCompact E → E⊆{v:E3|0 < inner ℝ v m} → ∀ᶠ j in (l:Filter ℕ),
        ∀w:closedBall (0:ℂ) 1,(w:ℂ)∈sphere 0 1 → (Y j).extension w∉E :=by
  let A:=fun j (p:s.carrier)=>a j • coordinateToEuclidean (s.position p)
  have ca(j:ℕ):Continuous (A j):=(continuous_const (y:=a j)).smul (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous)
  let d:=dist z x
  let η:=(inner ℝ z m-d)/2
  have ep:0<η:=by dsimp [η,d];linarith
  let C:=closedBall z (d+η)
  have room:d+η < inner ℝ z m:=by dsimp [η,d];linarith
  have kc:IsCompact C:=isCompact_closedBall _ _
  have ci:C⊆{v:E3|0 < inner ℝ v m}:=closed_ball_below_center_height_lies_in_open_halfspace unit room
  have dc:0≤d+η:=add_nonneg dist_nonneg ep.le
  have zc:z∈C:=mem_closedBall_self dc
  have xc:x∈C:=by change dist x z≤d+η;rw [dist_comm];dsimp [d];linarith
  obtain ⟨D,_,cuts⟩:=arbitrary_distinct_exterior_ball_components_yield_anchored_morrey_disks s
  suffices windows:∀ E:Set E3,IsCompact E → E⊆{v:E3|0 < inner ℝ v m} →
    ∃ (c:E3) (r b tol:ℝ),0<tol ∧ closedBall c b⊆{v:E3|0 < inner ℝ v m} ∧ E∪C⊆ball c (r-tol) ∧
      ∀ᶠ j in (l:Filter ℕ),∃ ρ∈Ioo r b,HasAnchoredMorreySeparator (range (A j)) c ρ r tol C by
    obtain ⟨Y,p,hit,avoid,esc⟩:=same_filter_exhausting_closed_physical_disks_of_morrey_windows finer m _ windows
    exact ⟨C,Y,p,kc,ci,hit,avoid,esc⟩
  intro E ec ei
  obtain ⟨δ,dp,event⟩:=halfspace_exhausting_balls_leave_fixed_anchor_room unit (ec.union kc)
    ⟨x,Or.inr xc⟩ (fun y hy=>hy.elim (fun h=>ei h) (fun h=>ci h)) dc room
  obtain ⟨T,lt,inside,clear⟩:=event.exists
  let c:=T • m
  let r:=T-δ/2
  let b:=T-δ/4
  let tol:=δ/4
  have tp:0<T:=by linarith
  have rp:0<r:=by dsimp [r];linarith
  have rb:r<b:=by dsimp [r,b];linarith
  have tb:b<T:=by dsimp [b];linarith
  have tip:0<tol:=by dsimp [tol];linarith
  have h:inner ℝ c m=T:=by dsimp [c];rw [real_inner_smul_left,real_inner_self_eq_norm_sq,unit];ring
  have cn:‖c‖=T:=by dsimp [c];rw [norm_smul,Real.norm_eq_abs,abs_of_pos tp,unit,mul_one]
  have clip:closedBall c b⊆{v:E3|0 < inner ℝ v m}:=closed_ball_below_center_height_lies_in_open_halfspace unit (h ▸ tb)
  have deep:E∪C⊆ball c (r-tol):=by
    intro v hv
    have old:dist v c<T-δ:=inside hv
    change dist v c<r-tol
    dsimp [r,tol];linarith
  refine ⟨c,r,b,tol,tip,clip,deep,?_⟩
  let e:=min (η/8) (δ/8)
  have ee:0<e:=lt_min (by positivity) (by positivity)
  have eη:e≤η/8:=min_le_left _ _
  have eδ:e≤δ/8:=min_le_right _ _
  have xk:x∈closedBall c b:=ball_subset_closedBall (ball_subset_ball (by dsimp [r,tol,b];linarith) (deep (Or.inr xc)))
  have zk:z∈closedBall c b:=ball_subset_closedBall (ball_subset_ball (by dsimp [r,tol,b];linarith) (deep (Or.inr zc)))
  have pairs:=compact_separated_support_portions_yield_distinct_approximating_components (l:=atTop) A ca sub
    (isCompact_closedBall c b) (fun y hy=>closed y (clip hy)) (fun y hy=>iso y (clip hy)) hits outside xk xf zk zl zf ee
  have sf:∀ᶠ j in atTop,a j*D<T-b:=by
    have lim:Tendsto (fun j=>a j*D) atTop (𝓝 0):=by simpa using shrinks.mul_const D
    exact lim (gt_mem_nhds (sub_pos.mpr tb))
  filter_upwards [finer pairs,finer sf] with j ⟨u,v,ux,vz,sep⟩ small
  have xin:A j u∈ball c r:=by
    have near:dist x c<T-δ:=inside (Or.inr xc)
    change dist (A j u) c<r
    exact (dist_triangle _ x c).trans_lt (by dsimp [r];linarith)
  have away(ρ:ℝ)(hr:ρ∈Ioo r b):v∉connectedComponentIn ((A j) ⁻¹' ball c ρ) u:=
    sep _ (ball_subset_closedBall.trans' (ball_subset_ball hr.2.le))
  have inter:dist (A j v) (A j u)<d+2*e:=by
    have t:=dist_triangle (A j v) z (A j u)
    have t':=dist_triangle z x (A j u)
    rw [dist_comm x (A j u)] at t'
    dsimp [d];linarith
  have pair:dist (A j v) c+dist (A j v) (A j u)<r:=by
    have t:=dist_triangle (A j v) z c
    change dist z c+(d+η)<T-δ at clear
    dsimp [r];linarith
  have far:a j*D+b≤‖c‖:=by rw [cn];linarith
  obtain ⟨ρ,between,raw⟩:=cuts (a j) (positive j) c r b tol rp rb far tip u v xin away pair
  refine ⟨ρ,between,raw.mono_anchor ?_⟩
  intro w hw
  have wd:dist w (A j v)≤dist (A j v) (A j u):=hw
  change dist w z≤d+η
  exact (dist_triangle w (A j v) z).trans (by linarith)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.distinct_support_portions_produce_exhausting_physical_separators
