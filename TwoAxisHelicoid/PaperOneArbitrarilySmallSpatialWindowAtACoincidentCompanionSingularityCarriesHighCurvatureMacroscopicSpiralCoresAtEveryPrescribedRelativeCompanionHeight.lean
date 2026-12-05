import TwoAxisHelicoid.PaperEveryPrescribedRealCompanionHeightIntervalOccursExactlyAlongOneOriginalMaterialPathConfinedToAnySpecifiedSmallBallAboutTheSameSingularity
import TwoAxisHelicoid.PaperEveryOriginalSampleNearANonzeroSingularityHasOneMacroscopicOppositePairCapturingEveryPointAtEightInnerRadii
import TwoAxisHelicoid.PaperAwayFromTheOriginEveryScaledOriginalShortPathControlsConjugate
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex Matrix InnerProductSpace
open scoped Matrix Topology RealInnerProductSpace ContDiff Manifold NNReal
/-- All points of a prescribed interval are simultaneously approximated by genuine high-curvature centers of macroscopic two-sheet graphs near the same physical point, relative to one shared companion anchor. -/
theorem one_tiny_spatial_window_contains_simultaneously_all_prescribed_companion_heights_to_arbitrary_accuracy_on_high_curvature_cores_of_genuine_macroscopic_opposite_spirals
    (s:PaperSurface){K:Set s.carrier}{Y:s.carrier→Fin 3→ℝ}{n:E3}(unit:‖n‖=1){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)(kc:IsCompact K)
    (law:∀ (p:ℂ→s.carrier) (u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖≤‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖)
    {a:ℕ→ℝ}(ap:∀i,0<a i)(shr:Tendsto a atTop (𝓝 0)){l:Filter ℕ}(finer:l≤atTop){x:E3}(nz:x≠0)
    (sing:∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun w=>a i • s.position w) p):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let Q:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (Y p)
    (∀t:ℝ,∃p b:ℕ→s.carrier,Tendsto (fun i=>X i (p i)) l (𝓝 x) ∧ Tendsto (fun i=>X i (b i)) l (𝓝 x) ∧
      Tendsto (fun i=>inner ℝ (Q i (p i)-Q i (b i)) n) l (𝓝 t)) →
    ∀{m:ℕ},24≤ m → ∀η>0,
    let κ:=fun i=>surfaceCurvatureScale (fun w=>a i • s.position w)
    ∃σ L C U:ℝ,0<σ ∧ σ≤η ∧ 0<L ∧ 1≤C ∧ 0<U ∧ ∀d>0,∀H T:ℝ,∀ᶠ i in l,
      ∃u:s.carrier,∃v:Icc (0:ℝ) T→s.carrier,X i u∈ball x d ∧ ∀y:Icc (0:ℝ) T,
        X i (v y)∈ball x d ∧ H<κ i (v y) ∧ 0<κ i (v y) ∧
        |inner ℝ (Q i (v y)-Q i u) n-y.val|<d ∧
        Nonempty (OppositelyOrientedOriginalInterleavingSheets s ν (a i) (v y) (C/κ i (v y)) L m σ) ∧
        ∀w:s.carrier,dist (X i w) (X i (v y))<8*(C/κ i (v y)) → HasShortPhysicalPath (X i) (v y) w (U/κ i (v y)):=by
  intro X Q all m turns η ep κ
  obtain ⟨σ,L,C,U,sp,sη,_,_,lp,cp,up,event⟩:=every_original_sample_at_a_nonzero_true_singularity_has_an_opposite_pair_with_uniform_capture_of_all_eight_inner_radii s ap shr x nz sing turns ep
  refine ⟨σ,L,C,U,sp,sη,lp,cp,up,?_⟩
  intro d dp H T
  let t:=min (d/4) (‖x‖/12)
  have xp:=norm_pos_iff.mpr nz
  have tp:0<t:=lt_min (by positivity) (by positivity)
  have td:t≤d/4:=min_le_left _ _
  have tx:t≤‖x‖/12:=min_le_right _ _
  obtain ⟨h,hp,use⟩:=event ν normal t tp H
  have ht:0< min h t:=lt_min hp tp
  have xs:min h t<‖x‖:=by linarith only [min_le_right h t,tx,xp]
  have levels:=every_prescribed_interval_of_relative_actual_companion_heights_is_realized_exactly_on_one_flow_of_material_points_in_any_small_ball_around_the_same_nonzero_singularity s kc law ap shr finer nz sing all (min h t) ht xs T
  have control:=scaled_original_end_companion_short_path_control_near_nonzero_point s kc Y law shr x (r:=‖x‖/4) (by linarith only [xp])
  filter_upwards [levels,use.filter_mono finer,control.filter_mono finer] with i path build short
  obtain ⟨u,b,γ,stay,values⟩:=path
  have one(y:Icc (0:ℝ) T):∃v:s.carrier,X i v∈ball x d ∧ H<κ i v ∧ 0<κ i v ∧
      |inner ℝ (Q i v-Q i u) n-y.val|<d ∧ Nonempty (OppositelyOrientedOriginalInterleavingSheets s ν (a i) v (C/κ i v) L m σ) ∧
      ∀w:s.carrier,dist (X i w) (X i v)<8*(C/κ i v) → HasShortPhysicalPath (X i) v w (U/κ i v):=by
    obtain ⟨j,eq⟩:=values y.val y.property
    let p:=γ j
    have near:=mem_ball.mp (stay j)
    change dist (X i p) x< min h t at near
    obtain ⟨v,pv,high,kp,pair,capture⟩:=build p (mem_ball.mpr (near.trans_le (min_le_left _ _)))
    have close:dist (X i p) x<t:=near.trans_le (min_le_right _ _)
    have small:dist (Q i v) (Q i p)≤t:=short p v t (by linarith only [close,tx,xp]) (by linarith only [tx,xp]) pv
    have eq':inner ℝ (Q i p-Q i u) n=y.val:=eq
    have transform:inner ℝ (Q i v-Q i u) n-y.val=inner ℝ (Q i v-Q i p) n:=by rw [←eq',←inner_sub_left];congr 1;abel
    have err:=abs_real_inner_le_norm (Q i v-Q i p) n
    rw [unit,mul_one,←dist_eq_norm] at err
    refine ⟨v,mem_ball.mpr (by linarith only [dist_triangle (X i v) (X i p) x,pv.dist_le,close,td,dp]),high,kp,?_,pair,capture⟩
    rw [transform]
    linarith only [err,small,td,dp]
  choose v prop using one
  refine ⟨u,v,?_,prop⟩
  have start:=mem_ball.mp (stay 0)
  rw [γ.source] at start
  exact mem_ball.mpr (by linarith only [start.trans_le (min_le_right _ _),td,dp])
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_tiny_spatial_window_contains_simultaneously_all_prescribed_companion_heights_to_arbitrary_accuracy_on_high_curvature_cores_of_genuine_macroscopic_opposite_spirals
