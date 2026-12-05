import TwoAxisHelicoid.PaperAMinimalLimitDiskWhoseIntersectionsWithACentralPlaneAreTangentialOffOneMarkedPointLiesInTheWholePlane
import TwoAxisHelicoid.TwoAxisSlabFoliationOfFlatPlane
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Analytic.Uniqueness
import TwoAxisHelicoid.PaperAnyFlatCentralPlaneOfAnArbitraryPuncturedTorusBlowdownContainsAtMostTwoNonzeroSingularities
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace Manifold ContDiff

/-- An actual immersed harmonic limit disk centered at a relatively isolated singularity of a flat plane
belongs to the central flat plane throughout its parameter ball. -/
theorem any_actual_harmonic_limit_disk_centered_at_a_relatively_isolated_singularity_of_a_flat_plane_lies_entirely_in_that_plane
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L){m:E3}(flat:IsFlatBlowdownPlane A m 0)
    (isolated:∀ᶠ x:E3 in 𝓝 0,inner ℝ x m=0 → x∈S → x=0)(Q:ActualRegularLimitPatch s a l L 0):
    ∀w∈ball (0:ℂ) (1/4096),inner ℝ m (coordinateToEuclidean (Q.position w))=0:=by
  let U:=ball (0:ℂ) (1/4096)
  have o:(0:ℂ)∈U:=mem_ball_self (by norm_num)
  let Z:=coordinateToEuclidean ∘ Q.position
  let T:=innerSL ℝ m
  have smooth(z)(hz:z∈U):DifferentiableAt ℝ Z z:=
    coordinateToEuclidean.differentiableAt.comp z (Q.analytic z hz).differentiableAt
  have dh(z)(hz:z∈U):fderiv ℝ Z z=coordinateToEuclidean.comp (fderiv ℝ Q.position z):=
    (coordinateToEuclidean.hasFDerivAt.comp z (Q.analytic z hz).differentiableAt.hasFDerivAt).fderiv
  have zero:Z 0=0:=Q.center
  let D:=fderiv ℝ Q.position 0
  obtain ⟨left,inv⟩:=D.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (Q.regular 0 o))
  let B:=left.toContinuousLinearMap
  have iden:B.comp D=(ContinuousLinearEquiv.refl ℝ ℂ:ℂ→L[ℝ]ℂ):=by
    ext z;exact LinearMap.congr_fun inv z
  have dx:=B.hasStrictFDerivAt.comp 0 ((Q.harmonic 0 o).1.hasStrictFDerivAt (by norm_num))
  change HasStrictFDerivAt (B ∘ Q.position) (B.comp D) 0 at dx
  rw [iden] at dx
  let e:=dx.toOpenPartialHomeomorph (B ∘ Q.position)
  have es:(0:ℂ)∈e.source:=dx.mem_toOpenPartialHomeomorph_source
  have limZ:Tendsto Z (𝓝 0) (𝓝 0):=zero ▸ (smooth 0 o).continuousAt.tendsto
  obtain ⟨r,rp,room⟩:=Metric.mem_nhds_iff.mp (inter_mem (inter_mem (e.open_source.mem_nhds es) (isOpen_ball.mem_nhds o)) (limZ isolated))
  have inside{w}(hw:w∈ball 0 r):w∈e.source ∩ U:=(room hw).1
  have avoid(z)(hz:z∈ball (0:ℂ) r)(ne:z≠0):Z z≠0:=by
    intro z0
    have eq:Q.position z=Q.position 0:=surfaceCartesianEquiv.symm.injective (z0.trans zero.symm)
    exact ne (e.injOn (inside hz).1 es (congrArg B eq))
  have height:(fun w=>inner ℝ (Z w) m)=T ∘ Z:=funext fun w=>real_inner_comm _ _
  have harmonic:HarmonicOnNhd (fun w=>inner ℝ (Z w) m) (ball 0 r):=by
    rw [height]
    exact fun w hw=>((Q.harmonic w (inside hw).2).comp_CLM coordinateToEuclidean).comp_CLM T
  have localflat:=an_immersed_harmonic_parameter_disk_through_the_origin_is_central_if_all_its_other_plane_intersections_are_tangential
    Z m harmonic (fun w hw=>smooth w (inside hw).2) (mem_ball_self rp) zero (by
      intro w hw ne onPlane v
      have hu: w∈U:=(inside hw).2
      have xr:Z w∈L\S:=⟨Q.in_limit w hu,fun xs=>avoid w hw ne ((room hw).2 onPlane xs)⟩
      have inTan:fderiv ℝ Q.position w v∈A.tangentPlane (Z w):=by
        rw [←A.tangentPlane_eq_of_patch xr Q hu rfl];exact ⟨v,rfl⟩
      rw [dh w hu]
      exact flat.2.2.2 _ xr onPlane _ (A.mem_leaf_self _) _ inTan)
  have analytic:AnalyticOnNhd ℝ (T ∘ Z) U:=fun z hz=>(T.analyticAt _).comp ((coordinateToEuclidean.analyticAt _).comp (Q.analytic z hz))
  have germ:T ∘ Z=ᶠ[𝓝 (0:ℂ)] 0:=by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self rp : (0:ℂ)∈ball 0 r)] with w hw
    change inner ℝ m (Z w)=0
    rw [real_inner_comm]
    exact localflat w hw
  exact analytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected o germ

theorem any_actual_harmonic_limit_disk_through_an_isolated_central_singularity_lies_in_the_central_plane
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L){m:E3}(flat:IsFlatBlowdownPlane A m 0)
    (isolated:S⊆{(0:E3)})(Q:ActualRegularLimitPatch s a l L 0):
    ∀w∈ball (0:ℂ) (1/4096),inner ℝ m (coordinateToEuclidean (Q.position w))=0:=
  any_actual_harmonic_limit_disk_centered_at_a_relatively_isolated_singularity_of_a_flat_plane_lies_entirely_in_that_plane A flat (.of_forall (fun _ _ xs=>isolated xs)) Q

/-- The two possible nonzero exceptional points of a genuine flat central plane stay outside
some fixed neighborhood of zero. This makes the entire harmonic disk planar. -/
theorem every_actual_harmonic_limit_disk_centered_at_zero_in_an_unmarked_raw_blowdown_lies_in_each_genuine_central_plane
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L){m:E3}(flat:IsFlatBlowdownPlane A m 0)
    (finite:((S∩{x:E3|inner ℝ x m=0}) \ {(0:E3)}).Finite)(Q:ActualRegularLimitPatch s a l L 0):
    ∀w∈ball (0:ℂ) (1/4096),inner ℝ m (coordinateToEuclidean (Q.position w))=0:=by
  apply any_actual_harmonic_limit_disk_centered_at_a_relatively_isolated_singularity_of_a_flat_plane_lies_entirely_in_that_plane A flat ?_ Q
  have near:(((S∩{x:E3|inner ℝ x m=0}) \ {(0:E3)})ᶜ)∈𝓝 (0:E3):=
    finite.isClosed.isOpen_compl.mem_nhds (fun h=>h.2 rfl)
  filter_upwards [near] with x hx plane xs
  by_contra ne
  exact hx ⟨⟨xs,plane⟩,ne⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_actual_harmonic_limit_disk_centered_at_a_relatively_isolated_singularity_of_a_flat_plane_lies_entirely_in_that_plane
#print axioms TwoAxisHelicoid.Paper.every_actual_harmonic_limit_disk_centered_at_zero_in_an_unmarked_raw_blowdown_lies_in_each_genuine_central_plane
#print axioms TwoAxisHelicoid.Paper.any_actual_harmonic_limit_disk_through_an_isolated_central_singularity_lies_in_the_central_plane
