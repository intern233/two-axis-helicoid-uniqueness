import TwoAxisHelicoid.PaperActualInfiniteSmoothDiskGraphs
import TwoAxisHelicoid.PaperAffineConcentrationLeafCoordinates
import TwoAxisHelicoid.RegularChartNormalStability
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Complex
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- On a planar concentration leaf the sections are actual ordered original sheets over
the specified Euclidean disk. No parametrization of the limit leaf is supplied. -/
theorem BlowdownRegularAtlas.unbounded_fiber_gives_actual_ordered_euclidean_disks
    {s : PaperSurface} {N : s.carrier → E3}
    (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) (hfiner : (l : Filter ℕ) ≤ atTop)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {y n:E3} (reg:y∈L \ S) (unit:‖n‖=1)
    (flat:∀p∈A.leaf y,inner ℝ p n=inner ℝ y n) (many:A.HasUnboundedNormalFiber y):
    let E:=normalReferencePlaneCoordinates unit
    let J:ℂ→L[ℝ]E3:=(normalReferencePlane n).subtypeL.comp E.toContinuousLinearEquiv.toContinuousLinearMap
    ∀r>0,∀R>r,(∀w∈ball (0:ℂ) R,y+J w∈A.leaf y)→∀ε>0,∀k:ℕ,∀ᶠ i in (l:Filter ℕ),
      ∃u:Fin k→ℂ→ℝ,∃f:Fin k→ℂ→s.carrier,(∀q,ContDiffOn ℝ ∞ (u q) (ball 0 r) ∧ ContinuousOn (f q) (ball 0 r)) ∧
        ∀w∈ball (0:ℂ) r,StrictMono (fun q=>u q w) ∧ ∀q,|u q w|+‖fderiv ℝ (u q) w‖<ε ∧
          a i • coordinateToEuclidean (s.position (f q w))=y+J w+u q w • n:=by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_isManifold reg
  let E:=normalReferencePlaneCoordinates unit
  let J:ℂ→L[ℝ]E3:=(normalReferencePlane n).subtypeL.comp E.toContinuousLinearEquiv.toContinuousLinearMap
  dsimp only
  intro r rp R big inside ε ep k
  let Ω:=ball (0:ℂ) R
  obtain ⟨F,sf,pos⟩:=A.affine_parameter_on_flat_leaf reg unit y flat Ω isOpen_ball inside
  let Y:=IntrinsicBlowdownLeaf.cartesian A ∘ F
  let D:=surfaceCartesianEquiv.toContinuousLinearMap.comp J
  have ji:Injective J:=fun u v eq=>E.injective (Subtype.ext eq)
  have di:Injective D:=surfaceCartesianEquiv.injective.comp ji
  have deriv(z:ℂ)(hz:z∈Ω):HasFDerivAt Y D z:=by
    apply (surfaceCartesianEquiv.toContinuousLinearMap.hasFDerivAt.comp z (J.hasFDerivAt.const_add y)).congr_of_eventuallyEq
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact congrArg surfaceCartesianEquiv (pos w hw)
  have sm(z:ℂ)(hz:z∈Ω):ContDiffAt ℝ ∞ Y z:=by
    apply (surfaceCartesianEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp z (contDiffAt_const.add J.contDiff.contDiffAt)).congr_of_eventuallyEq
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact congrArg surfaceCartesianEquiv (pos w hw)
  have geom(z:ℂ)(hz:z∈Ω):ContDiffAt ℝ ∞ Y z ∧ Injective (fderiv ℝ Y z):=⟨sm z hz,(deriv z hz).fderiv.symm ▸ di⟩
  have z0:(0:ℂ)∈Ω:=mem_ball_self (rp.trans big)
  let m:=euclideanUnitChartNormal Y 0
  have mu:‖m‖=1:=euclideanUnitChartNormal_unit (geom 0 z0).2
  have mc(z:ℂ)(hz:z∈Ω):euclideanUnitChartNormal Y z=m:=by
    simp only [m,euclideanUnitChartNormal,surfaceTangentCross,(deriv z hz).fderiv,(deriv 0 z0).fderiv]
  have off(v:ℂ):inner ℝ (J v) n=0:=(normalReferencePlane_mem n (J v)).mp (E v).property
  have off'(v:ℂ):inner ℝ (J v) m=0:=by
    let e:=OpenPartialHomeomorph.refl ℂ
    apply (chartEuclideanTangent_iff_unitNormal (F:=Y) (e:=e) (z:=0) (geom 0 z0).2 _).mp
    exact ⟨v,by change coordinateToEuclidean (fderiv ℝ Y 0 v)=J v;rw [(deriv 0 z0).fderiv];rfl⟩
  have sign:m=n ∨ m= -n:=regular_plane_unit_normal_choices ji unit mu off off'
  have origin:(F 0).position=y:=by simpa only [map_zero,add_zero] using pos 0 z0
  let t:ℝ:=(r+R)/2
  have small:r<t:=by dsimp [t];linarith
  have within:closedBall (0:ℂ) t⊆Ω:=closedBall_subset_ball (by dsimp [t];linarith)
  have graphs:=A.unbounded_fiber_produces_small_ordered_smooth_disk_graphs hN_cont hN_unit hN_perp hfiner regular hits outside reg F Ω isOpen_ball sf geom (origin.symm ▸ many) r rp t small within ε ep k
  filter_upwards [graphs] with i family
  obtain ⟨u,f,cont,data⟩:=family
  have sheet(w:ℂ)(hw:w∈ball (0:ℂ) r)(q:Fin k):
      a i • coordinateToEuclidean (s.position (f q w))=y+J w+u q w • m:=by
    have h:=((data w hw).2 q).2
    change _=coordinateToEuclidean (Y w)+u q w • euclideanUnitChartNormal Y w at h
    rw [mc w (ball_subset_ball big.le hw)] at h
    exact h.trans (congrArg (·+u q w • m) ((surfaceEuclidean_toCartesian _).trans (pos w (ball_subset_ball big.le hw))))
  rcases sign with plus|minus
  · exact ⟨u,f,cont,fun w hw=>⟨(data w hw).1,fun q=>⟨((data w hw).2 q).1,(sheet w hw q).trans (congrArg (fun v:E3=>y+J w+u q w • v) plus)⟩⟩⟩
  · refine ⟨fun q=> -(u q.rev),fun q=>f q.rev,fun q=>⟨(cont q.rev).1.neg,(cont q.rev).2⟩,?_⟩
    intro w hw
    refine ⟨fun q p qp=>neg_lt_neg ((data w hw).1 (Fin.rev_lt_rev.mpr qp)),?_⟩
    intro q
    refine ⟨?_,?_⟩
    · simpa only [Pi.neg_apply,abs_neg,fderiv_neg,norm_neg] using ((data w hw).2 q.rev).1
    · simpa only [minus,smul_neg,Pi.neg_apply,neg_smul] using sheet w hw q.rev
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.unbounded_fiber_gives_actual_ordered_euclidean_disks
