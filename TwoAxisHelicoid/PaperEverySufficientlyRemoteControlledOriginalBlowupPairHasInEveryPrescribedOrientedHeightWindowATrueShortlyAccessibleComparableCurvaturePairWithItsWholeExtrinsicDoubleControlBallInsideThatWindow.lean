import TwoAxisHelicoid.PaperAllSufficientlyControlledRemoteUnitCurvatureCoresOfAnUnmarkedOriginalSurfaceHaveComparableSuccessorsInEveryOrientedHeightWindowWithOneUniformConstant
import TwoAxisHelicoid.PaperAllSheetsInAnyMultipleOfTheSelectedOriginalCurvatureLengthAdmitShortPaths
import TwoAxisHelicoid.EmbeddedCurvaturePointPicking
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- One normalized, remote original curvature core gives genuine point-picked
blow-up pairs in every oriented affine height window. Their full extrinsic
curvature-control balls remain in that window, and every point of each ball
is joined to the initial core by an actual uniformly short material path. -/
theorem every_sufficiently_controlled_remote_original_core_has_a_comparably_curved_blowup_pair_with_its_whole_shortly_accessible_extrinsic_double_control_ball_in_each_prescribed_height_window
    (s:PaperSurface)(H:ℝ){ε:ℝ}(ep:0<ε):
    ∃N L δ θ:ℝ,0<N ∧ 0<L ∧ 0<δ ∧ 0<θ ∧ ∀b>0,∀p:s.carrier,
      let X:=coordinateToEuclidean ∘ s.position
      let P:=fun y:s.carrier=>b • X y
      let Z:=fun y=>P y-P p
      let k:=surfaceCurvatureScale (fun y=>b • s.position y)
      N<‖X p‖ → N<b*‖X p‖ → k p=1 → (∀y,‖Z y‖<N→k y≤2) →
      ∀n:E3,‖n‖=1→∃q:s.carrier,δ≤k q ∧ k q≤2 ∧
        ∀v:s.carrier,dist (P v) (P q)≤θ/k q →
          |⟪Z v,n⟫-H|<ε ∧ k v≤2*k q ∧ HasShortPhysicalPath P p v L:=by
  let R:=ε/8
  have rp:0<R:=by dsimp [R];positivity
  obtain ⟨K,seeds⟩:=uniformly_comparable_original_curvature_cores_in_each_prescribed_oriented_height_window_of_every_sufficiently_controlled_remote_blowup_pair s H (half_pos ep)
  let T:=(K:ℝ)+2*R+1
  have tp:0<T:=by dsimp [T];positivity
  obtain ⟨L,J,lp,jp,all⟩:=all_original_sheets_in_any_multiple_of_a_controlled_curvature_length_have_short_paths T tp
  obtain ⟨B,bp,reach⟩:=all s
  let N:=T+2*B+2*J+L+2
  let δ:=((K:ℝ)+1)⁻¹
  have δp:0<δ:=by dsimp [δ];positivity
  refine ⟨N,L,δ,R*δ,by dsimp [N];positivity,lp,δp,mul_pos rp δp,?_⟩
  intro b pos p X P Z k raw far norm cap n unit
  have Tless:T<N:=by dsimp [N];linarith
  have Kless:(K:ℝ)<N:=by dsimp [N,T];linarith
  let Y:=centeredCurvatureDilation s.position p b
  have uncenter(v:s.carrier):k v=surfaceCurvatureScale s.position v/b:=by simpa only [sub_zero] using positive_surface_dilation_curvature s.regular_charts s.minimal pos 0 v
  have center(v:s.carrier):surfaceCurvatureScale Y v=k v:=(positive_surface_dilation_curvature s.regular_charts s.minimal pos (s.position p) v).trans (uncenter v).symm
  have ident(v:s.carrier):coordinateToEuclidean (Y v)=Z v:=by change coordinateToEuclidean (b • (s.position v-s.position p))=_;simp only [map_smul,map_sub,smul_sub];rfl
  have farPath:b*B+J≤‖P p‖:=by
    change b*B+J≤‖b • X p‖
    rw [norm_smul,Real.norm_of_nonneg pos.le]
    have h₁:2*B<‖X p‖:=by dsimp [N] at raw;linarith
    have h₂:2*J<b*‖X p‖:=by dsimp [N] at far;linarith
    nlinarith only [h₂,mul_lt_mul_of_pos_left h₁ pos]
  have reachAll(v:s.carrier)(near:‖Z v‖<T):HasShortPhysicalPath P p v L ∧ k v≤2:=by
    have small:∀v:s.carrier,HasShortPhysicalPath P p v ((L+1)/k p)→ k v≤2*k p:=by
      intro y path
      rw [norm,div_one] at path
      rw [norm,mul_one]
      apply cap
      change ‖P y-P p‖<N
      rw [←dist_eq_norm]
      apply path.dist_le.trans_lt
      dsimp [N];linarith
    have h:=reach b pos p (show 0<k p by rw [norm];norm_num) (show b*B+J/(k p)≤‖P p‖ by rwa [norm,div_one]) small v
    change (dist (P v) (P p)<T/k p)→HasShortPhysicalPath P p v (L/k p) ∧ k v≤2*k p at h
    rw [norm,div_one,div_one,mul_one] at h
    exact h (by simpa only [dist_eq_norm] using near)
  obtain ⟨w,wNear,wHot,wHeight⟩:=seeds b pos p (Kless.trans raw) (Kless.trans far) (by rw [center,norm])
    (fun y hy=>by rw [center];apply cap;apply lt_trans _ Kless;rw [←ident];exact hy) n unit
  change ‖coordinateToEuclidean (Y w)‖<(K:ℝ) at wNear
  change |⟪coordinateToEuclidean (Y w),n⟫-H|<ε/2 at wHeight
  rw [ident] at wNear wHeight
  have kw:δ≤k w:=by
    change ((K:ℝ)+1)⁻¹≤k w
    rw [←one_div,div_le_iff₀ (by positivity)]
    linarith only [wHot]
  have emb:IsClosedEmbedding P:=(Homeomorph.smulOfNeZero b pos.ne').isClosedEmbedding.comp (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding)
  have cont:Continuous k:=by rw [funext uncenter];exact (surfaceCurvatureScale_continuous s.regular_charts s.minimal).div_const b
  obtain ⟨q,r,qr,limit,_,sub,large,qhot,double⟩:=closed_embedding_linear_point_selection emb cont w rp (δp.trans_le kw)
  have δq:δ≤k q:=by
    by_contra! no
    nlinarith only [mul_le_mul_of_nonneg_left kw rp.le,large,mul_le_mul_of_nonneg_right limit qhot.le,mul_lt_mul_of_pos_left no rp]
  have join(v:s.carrier)(near:dist (P v) (P q)≤r):‖Z v‖<T:=by
    have close:=sub v near
    have tri:=dist_triangle (P v) (P w) (P p)
    change ‖P v-P p‖<T
    rw [←dist_eq_norm]
    change ‖P w-P p‖<(K:ℝ) at wNear
    rw [←dist_eq_norm] at wNear
    dsimp only [T]
    linarith only [close,tri,wNear]
  refine ⟨q,δq,(reachAll q (join q (by rw [dist_self];exact qr.le))).2,?_⟩
  intro v h
  have near:dist (P v) (P q)≤r:=h.trans ((div_le_iff₀ qhot).mpr ((mul_le_mul_of_nonneg_left kw rp.le).trans large))
  have close:=sub v near
  have tilt:|⟪Z v,n⟫-⟪Z w,n⟫|≤2*R:=by
    rw [←inner_sub_left]
    have bound:=abs_real_inner_le_norm (Z v-Z w) n
    rw [unit,mul_one] at bound
    apply bound.trans
    change ‖(P v-P p)-(P w-P p)‖≤_
    rw [sub_sub_sub_cancel_right,←dist_eq_norm]
    exact close
  have total:=abs_add_le (⟪Z v,n⟫-⟪Z w,n⟫) (⟪Z w,n⟫-H)
  rw [sub_add_sub_cancel] at total
  exact ⟨by dsimp [R] at tilt;linarith only [tilt,total,wHeight,ep],double v near,(reachAll v (join v near)).1⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_sufficiently_controlled_remote_original_core_has_a_comparably_curved_blowup_pair_with_its_whole_shortly_accessible_extrinsic_double_control_ball_in_each_prescribed_height_window
