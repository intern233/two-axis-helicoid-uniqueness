import TwoAxisHelicoid.PaperPointwiseMarkedCurvatureConcentrationProducesOneGenuineSingularBlowdown
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology Manifold ContDiff RealInnerProductSpace

theorem aligned_positive_original_coordinate_axes_are_equal {m n:E3}(hm:m=e1 ∨ m=e3)(hn:n=e1 ∨ n=e3)
    {t:ℝ}(eq:m=t • n):m=n:=by
  rcases hm with rfl|rfl <;> rcases hn with rfl|rfl
  · rfl
  · have co:=congrArg (fun p:E3=>p 0) eq
    norm_num [e1,e3,coordinateToEuclidean] at co
  · have co:=congrArg (fun p:E3=>p 2) eq
    norm_num [e1,e3,coordinateToEuclidean] at co
  · rfl

/-- A single true unit-pole singularity identifies the frame of the
original surface on all scales, so the polar conclusions and the regular
central plane use exactly the same coordinate axis. -/
theorem no_fill_all_marked_poles_and_every_regular_equator_use_one_true_frame
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    (j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph M ℂ){r R:ℝ}(rp:0<r)(rr:r<R)
    (atlas:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (core:IsCompact d.sourceᶜ)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (rad:Tendsto (fun x=>‖d x‖) (cocompact M) (𝓝 r))
    (cofinal:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K):
    ∃(m:E3)(g:RoundEndIdealCircle r→ℝ)(u v:RoundEndIdealCircle r),(m=e1 ∨ m=e3) ∧ Continuous g ∧ 0<g u ∧ g v<0 ∧
    (∀(a:ℕ→ℝ) (_shrinks:Tendsto a atTop (𝓝 0))
    {l:Ultrafilter ℕ} (_finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) (_origin:(0:E3)∈S)
    (_blowup:∀ z∈S,∀ V∈𝓝 z,∀ B:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (_regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a n • s.position q) p≤B)
    (_hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ n in atTop,∃ p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V)
    (_outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V),
      IsFlatBlowdownPlane A m 0) ∧
    ∀w:RoundEndIdealCircle r,
      (0≤g w ∧ OriginalMarkedCurvatureConcentration s (d ∘ j) m w) ∨
      (g w≤0 ∧ OriginalMarkedCurvatureConcentration s (d ∘ j) (-m) w) := by
  obtain ⟨m,g,u,v,axis,gc,gu,gv,marked⟩:=no_fill_each_ideal_point_has_genuine_curvature_concentration_at_a_matching_unit_pole
    s hs normal hS no horizontal vertical j jp d rp rr atlas core target rad cofinal
  have plus:OriginalMarkedCurvatureConcentration s (d ∘ j) m u:=( (marked u).resolve_right (fun bad=>gu.not_ge bad.1)).2
  obtain ⟨a,P,L,l,A,sh,finer,org,blow,reg,hits,outside,ms,_⟩:=
    original_joint_curvature_concentration_gives_a_single_raw_singularity_with_the_prescribed_mark s (d ∘ j) m u plus
  obtain ⟨m',axis',_,all⟩:=no_fill_one_true_axis_contains_every_raw_blowdown_singularity s hs normal hS no horizontal vertical
  have line:=((all a sh finer A org blow reg hits outside).2 m ms).1
  have same:=aligned_positive_original_coordinate_axes_are_equal axis axis' line
  subst m'
  refine ⟨m,g,u,v,axis,gc,gu,gv,?_,marked⟩
  intro a sh l fine T L A org blow reg hits outside
  exact (all a sh fine A org blow reg hits outside).1
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.aligned_positive_original_coordinate_axes_are_equal
#print axioms TwoAxisHelicoid.Paper.no_fill_all_marked_poles_and_every_regular_equator_use_one_true_frame
