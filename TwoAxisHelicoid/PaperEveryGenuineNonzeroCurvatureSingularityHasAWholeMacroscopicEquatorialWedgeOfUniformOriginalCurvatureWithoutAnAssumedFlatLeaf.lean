import TwoAxisHelicoid.PaperEveryNonzeroRawSingularityHasACofinalSequenceOfMacroscopicTrueCurvatureFramesWithACommonLimitNormal
import TwoAxisHelicoid.PaperAnAlignedAnchoredFrameControlsTheVerticalPartOfEveryNearbyOriginalPhysicalChord
import TwoAxisHelicoid.PaperAnyNearlyHorizontalIntermediateChordInAnAnchoredGraphFrameHasControlledCurvature
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex Matrix InnerProductSpace
open scoped Matrix Topology RealInnerProductSpace ContDiff Manifold

/-- A nonzero singularity of a raw shrinking sequence, with no atlas or
prior limiting leaf, selects a common physical normal and cofinal
scales. Every point of the equatorial wedge then has a full genuine
material curvature ball of size proportional to its distance from the
singularity, including samples on other material components. -/
theorem every_nonzero_raw_singularity_has_a_macroscopic_equatorial_wedge_of_controlled_original_curvature_without_any_flat_leaf_hypothesis :
    ∃γ>0,∀(s:PaperSurface){a:ℕ→ℝ},(∀i,0<a i) → Tendsto a atTop (𝓝 0) →
    ∀z:E3,z≠0 →
    (∀V∈𝓝 z,∀K:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧ K<surfaceCurvatureScale (fun q=>a i • s.position q) p) →
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let κ:=fun i=>surfaceCurvatureScale (fun q=>a i • s.position q)
    ∃(m:E3)(ι:ℕ→ℕ)(R:ℝ),‖m‖=1 ∧ Tendsto ι atTop atTop ∧ 0<R ∧
      ∀w:E3,w≠z → dist w z<R → |inner ℝ (w-z) m|≤γ*dist w z →
      ∀ᶠ j in atTop,∀x:s.carrier,dist (X (ι j) x) w<γ*dist w z/8 → κ (ι j) x≤1/(γ*dist w z) :=by
  obtain ⟨η,Q,ep,es,qp,cone⟩:=any_nearly_horizontal_intermediate_original_chord_has_controlled_curvature
  refine ⟨η/16,by positivity,?_⟩
  intro s a ap shr z nz sing X κ
  obtain ⟨σ,L,ι,q,ℓ,G,M,m,sp,ss,Lp,it,lpos,lzero,qzero,mu,Mlim,frame⟩:=any_nonzero_singularity_of_any_original_shrinking_sequence_has_macroscopic_anchored_graphs_with_a_common_limiting_normal s ap shr nz sing ep
  obtain ⟨B,_,control⟩:=cone s
  have zn:=norm_pos_iff.mpr nz
  let R:=min (L/8) (‖z‖/(16*(Q+1)))
  have Rp:0<R:=lt_min (by positivity) (div_pos zn (by positivity))
  refine ⟨m,ι,R,mu,it,Rp,?_⟩
  intro w ne close angle
  let d:=dist w z
  have dp:0<d:=dist_pos.mpr ne
  have dL:d<L/8:=close.trans_le (min_le_left _ _)
  have dz:d*(16*(Q+1))<‖z‖:=(lt_div_iff₀ (by positivity)).mp (close.trans_le (min_le_right _ _))
  have ed:η*d≤d:=by nlinarith only [mul_le_mul_of_nonneg_right es dp.le,dp]
  let θ:=η*d/128
  have θp:0<θ:=by dsimp only [θ];positivity
  let E:ℝ:=4+2*Real.pi*(24:ℝ)
  have Ep:0<E:=by dsimp only [E];positivity
  have length:∀ᶠ j in atTop,E*ℓ j<η*d/4:=by
    exact (show Tendsto (fun j=>E*ℓ j) atTop (𝓝 0) by simpa only [mul_zero] using lzero.const_mul E).eventually_lt_const (by positivity)
  have around:∀ᶠ j in atTop,dist (X (ι j) (q j)) z<θ:=Metric.tendsto_nhds.mp qzero θ θp
  have normal:∀ᶠ j in atTop,dist (M j) m<η/16:=Metric.tendsto_nhds.mp Mlim _ (by positivity)
  have tiny:∀ᶠ j in atTop,a (ι j)*B<‖z‖/4:=(show Tendsto (fun j=>a (ι j)*B) atTop (𝓝 0) by simpa only [zero_mul,Function.comp_apply] using (shr.comp it).mul_const B).eventually_lt_const (by positivity)
  filter_upwards [length,around,normal,tiny] with j el qz nm aB
  intro x xw
  change |inner ℝ (w-z) m|≤(η/16)*d at angle
  have nearx:dist (X (ι j) x) w<θ:=by dsimp only [θ];nlinarith only [xw]
  have linear(v:E3)(h:inner ℝ v m=0):|((G j).T (surfaceCartesianEquiv v)) 2|≤(η/16)*‖v‖:=by
    rw [←(frame j).2]
    have eq:inner ℝ v (M j-m)=inner ℝ v (M j):=by rw [inner_sub_right,h,sub_zero]
    rw [←eq]
    have n:‖M j-m‖≤η/16:=by simpa only [dist_eq_norm] using nm.le
    exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left n (norm_nonneg _)).trans_eq (mul_comm _ _))
  let d':=dist (X (ι j) x) (X (ι j) (q j))
  have lo:d≤dist (X (ι j) x) w+d'+dist (X (ι j) (q j)) z:=by
    have t:=dist_triangle w (X (ι j) x) z
    rw [dist_comm w (X (ι j) x)] at t
    linarith only [t,dist_triangle (X (ι j) x) (X (ι j) (q j)) z]
  have hi:d'≤dist (X (ι j) x) w+d+dist (X (ι j) (q j)) z:=by
    have t:=dist_triangle (X (ι j) x) w (X (ι j) (q j))
    have v:=dist_triangle w z (X (ι j) (q j))
    rw [dist_comm z (X (ι j) (q j))] at v
    linarith only [t,v]
  change dist (X (ι j) (q j)) z<η*d/128 at qz
  change dist (X (ι j) x) w<η*d/128 at nearx
  have lower:d/2≤d':=by linarith only [lo,nearx,qz,ed,dp]
  have upper:d'<2*d:=by linarith only [hi,nearx,qz,ed,dp]
  have chord:=the_vertical_component_of_a_chord_in_an_aligned_graph_frame_is_stable_under_endpoint_errors (G j).T (G j).graph.orthogonal mu (by positivity:0≤η/16) linear (X (ι j) x) w (X (ι j) (q j)) z
  let Y:=fun v=>a (ι j) • s.position v
  have realEq:surfaceCartesianEquiv (X (ι j) x-X (ι j) (q j))=Y x-Y (q j):=by simp only [X,Y,map_sub,map_smul,surfaceCartesian_toEuclidean]
  rw [realEq] at chord
  have tilt:|(G j).T (Y x-Y (q j)) 2|≤η*d':=by nlinarith only [chord,angle,qz,nearx,mul_le_mul_of_nonneg_left lower ep.le,mul_pos ep dp]
  have orig:‖z‖≤dist (X (ι j) x) w+d+‖X (ι j) x‖:=by
    have b:‖z‖≤dist z (X (ι j) x)+‖X (ι j) x‖:=by simpa only [dist_zero_right] using dist_triangle z (X (ι j) x) 0
    rw [dist_comm z (X (ι j) x)] at b
    linarith only [b,dist_triangle (X (ι j) x) w z]
  have room:a (ι j)*B+Q*d'≤‖X (ι j) x‖:=by nlinarith only [orig,aB,dz,ed,nearx,dp,zn,mul_le_mul_of_nonneg_left upper.le qp.le,mul_nonneg qp.le dp.le]
  have thin:E*ℓ j≤η*d':=by nlinarith only [el,mul_le_mul_of_nonneg_left lower ep.le,mul_pos ep dp]
  have cur:=control (a (ι j)) (ap _) (q j) x (G j) (by decide) (lpos j) sp.le ss (by linarith only [lower,dp]:0<d') (by linarith only [upper,dL,Lp]:2*d'<L) thin tilt room
  change η*d'*κ (ι j) x<1 at cur
  change κ (ι j) x≤1/((η/16)*d)
  by_contra! bad
  have pos:0<κ (ι j) x:=(div_pos zero_lt_one (by positivity:0<(η/16)*d)).trans bad
  have large:1<κ (ι j) x*((η/16)*d):=(div_lt_iff₀ (by positivity)).mp bad
  have monot:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lower ep.le) pos.le
  nlinarith only [cur,large,monot]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_nonzero_raw_singularity_has_a_macroscopic_equatorial_wedge_of_controlled_original_curvature_without_any_flat_leaf_hypothesis
