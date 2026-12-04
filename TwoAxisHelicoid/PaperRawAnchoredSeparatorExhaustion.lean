import TwoAxisHelicoid.PaperScaledAnchoredMorreyDisks
import TwoAxisHelicoid.PaperPositiveAnchorBall
import TwoAxisHelicoid.PaperRawSingleSheetCompactContinuousLift

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric Manifold InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- A compact piece of the multiplicity-one leaf and a pair with a positive
vertical margin produce actual spanning-disk separators on all sufficiently
large approximants, in balls exhausting the open halfspace. All disks
meet one fixed compact anchor that stays strictly inside the halfspace. -/
theorem raw_single_compact_anchors_give_exhausting_morrey_separators
    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) (shrinks:Tendsto a atTop (𝓝 0))
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) {K:Set E3} (kc:IsCompact K) (conn:IsPreconnected K)
    (reg:K⊆L \ S)
    (regular:∀ z∈K,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ z∈K,∀ V∈𝓝 z,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (N:s.carrier→E3) (nc:Continuous N) (un:∀ p,‖N p‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (single:∀ z∈K,¬HasDoubleNormalSheets s N a l S L z)
    {m y z:E3} (um:‖m‖=1) (axis:m=coordinateToEuclidean ![0,1,0] ∨ m= -coordinateToEuclidean ![0,1,0])
    (side:∀ v∈K,0 < inner ℝ v m) (yk:y∈K) (zk:z∈K) (margin:dist (halfTurnY_E3 z) y < inner ℝ (halfTurnY_E3 z) m) :
    ∃ C:Set E3,IsCompact C ∧ C⊆{v:E3|0 < inner ℝ v m} ∧
      ∀ E:Set E3,IsCompact E → E⊆{v:E3|0 < inner ℝ v m} →
      ∃ (c:E3) (r b tol:ℝ),0<tol ∧ closedBall c b⊆{v:E3|0 < inner ℝ v m} ∧ E∪C⊆ball c (r-tol) ∧
        ∀ᶠ j in (l:Filter ℕ),∃ ρ∈Ioo r b,
          HasAnchoredMorreySeparator (range (fun p:s.carrier=>a j • coordinateToEuclidean (s.position p))) c ρ r tol C := by
  let w:=halfTurnY_E3 z
  let d:=dist w y
  let η:=(inner ℝ w m-d)/2
  have ep:0<η:=by dsimp [η,w,d];linarith
  let C:=closedBall w (d+η)
  have cc:IsCompact C:=isCompact_closedBall _ _
  have room:d+η < inner ℝ w m:=by dsimp [η];linarith
  have cp:C⊆{v:E3|0 < inner ℝ v m}:=closed_ball_below_center_height_lies_in_open_halfspace um room
  obtain ⟨U,π,_,inc,cont,_,uniform⟩:=raw_single_sheet_compact_sets_have_continuous_uniform_lifts
    finer A kc ⟨y,yk⟩ reg regular hits N nc un orth single
  obtain ⟨D,J,_,act,disks⟩:=scaled_axial_ball_window_yields_anchored_morrey_disks s horizontal vertical
  refine ⟨C,cc,cp,?_⟩
  intro E ec epos
  let W:=K∪(E∪C)
  have wc:IsCompact W:=kc.union (ec.union cc)
  have wp(v:E3)(vin:v∈W):0 < inner ℝ v m:=vin.elim (side _) (fun vv=>vv.elim (fun h=>epos h) (fun h=>cp h))
  obtain ⟨δ,dp,exh⟩:=halfspace_exhausting_balls_leave_fixed_anchor_room um wc ⟨y,Or.inl yk⟩ wp
    (add_nonneg dist_nonneg ep.le) room
  obtain ⟨T,large,inside,clear⟩:=exh.exists
  have tp:0<T:=by linarith
  let c:=T • m
  let r:=T-δ/2
  let b:=T-δ/4
  let tol:=δ/4
  have rp:0<r:=by dsimp [r];linarith
  have rb:r<b:=by dsimp [r,b];linarith
  have tb:b<T:=by dsimp [b];linarith
  have tolpos:0<tol:=div_pos dp (by norm_num)
  have height:inner ℝ c m=T:=by dsimp [c];rw [real_inner_smul_left,real_inner_self_eq_norm_sq,um];ring
  have clb:closedBall c b⊆{v:E3|0 < inner ℝ v m}:=closed_ball_below_center_height_lies_in_open_halfspace um (height ▸ tb)
  have away:E∪C⊆ball c (r-tol):=by
    intro v hv
    have near:dist v c<T-δ:=inside (Or.inr hv)
    change dist v c<r-tol
    dsimp [r,tol];linarith
  refine ⟨c,r,b,tol,tolpos,clb,away,?_⟩
  obtain ⟨t,te,center⟩:∃ t:ℝ,|t|=T ∧ c=coordinateToEuclidean ![0,t,0]:=by
    rcases axis with rfl|rfl
    · refine ⟨T,abs_of_pos tp,?_⟩
      change T • coordinateToEuclidean ![0,1,0]=coordinateToEuclidean ![0,T,0]
      rw [←map_smul];congr 1;ext i;fin_cases i <;> simp
    · refine ⟨-T,by rw [abs_neg,abs_of_pos tp],?_⟩
      change T • (-coordinateToEuclidean ![0,1,0])=coordinateToEuclidean ![0,-T,0]
      rw [smul_neg,←map_smul,←map_neg];congr 1;ext i;fin_cases i <;> simp
  let e:=min (η/8) (δ/8)
  have ee:0<e:=lt_min (by positivity) (by positivity)
  have eη:e≤η/8:=min_le_left _ _
  have eδ:e≤δ/8:=min_le_right _ _
  have sf:∀ᶠ j in atTop,a j*D<T-b:=by
    have lim:Tendsto (fun j=>a j*D) atTop (𝓝 0):=by simpa using shrinks.mul_const D
    exact lim (gt_mem_nhds (sub_pos.mpr tb))
  filter_upwards [cont,Metric.tendstoUniformlyOn_iff.mp uniform e ee,finer sf] with j cj close small
  let Y:=fun p:s.carrier=>a j • coordinateToEuclidean (s.position p)
  have distj(v:E3)(vin:v∈K):dist (Y (π j v)) v<e:=by rw [dist_comm];exact close v vin
  let K':=π j '' K
  have maps:MapsTo Y K' (ball c r):=by
    rintro _ ⟨v,vk,rfl⟩
    have fin:dist v c<T-δ:=inside (Or.inl vk)
    exact (dist_triangle _ v c).trans_lt (by dsimp [r];linarith [distj v vk])
  let p:=π j y
  let q:=π j z
  have yp:dist (Y p) y<e:=distj y yk
  have wq:dist (Y (J q)) w<e:=by
    change dist (a j • coordinateToEuclidean (s.position (J q))) (halfTurnY_E3 z)<e
    rw [show coordinateToEuclidean (s.position (J q))=halfTurnY_E3 (coordinateToEuclidean (s.position q)) from act q,
      ←map_smul,halfTurnY_E3.dist_map]
    exact distj z zk
  have pair:dist (Y (J q)) (Y p)<d+2*e:=by
    have tri:=dist_triangle (Y (J q)) w (Y p)
    have sec:=dist_triangle w y (Y p)
    rw [dist_comm y (Y p)] at sec
    dsimp [d];linarith
  have bound:dist (Y (J q)) c+dist (Y (J q)) (Y p)<r:=by
    have tri:=dist_triangle (Y (J q)) w c
    change dist w c+(d+η)<T-δ at clear
    dsimp [r];linarith
  have far:a j*D+b≤|t|:=by rw [te];linarith
  obtain ⟨ρ,ρin,data⟩:=disks (a j) (A.positive j) t r b tol rp rb far tolpos K'
    (conn.image _ (cj.mono inc)) (center ▸ maps) p (mem_image_of_mem _ yk) q (mem_image_of_mem _ zk) (center ▸ bound)
  refine ⟨ρ,ρin,?_⟩
  rw [center]
  exact data.mono_anchor (fun v hv=>(dist_triangle v (Y (J q)) w).trans (by
    have h:dist v (Y (J q))≤dist (Y (J q)) (Y p):=hv
    change dist v (Y (J q))+dist (Y (J q)) w≤d+η
    linarith))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_single_compact_anchors_give_exhausting_morrey_separators
