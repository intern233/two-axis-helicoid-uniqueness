import TwoAxisHelicoid.PaperEitherActualAxisSeparatesIdealWindows
import TwoAxisHelicoid.PaperOneCoordinatePlaneForEveryTwoAxisBlowdown
import TwoAxisHelicoid.PaperSeparatedTrueAxesRegularizePuncturedCentralPlane
import TwoAxisHelicoid.PaperAxialSingularConfinementFromRegularCentralPlane
import TwoAxisHelicoid.PaperRawTwoAxisUnboundedCurvature
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric
open scoped Manifold ContDiff RealInnerProductSpace
/-- The no-fill hypothesis on a genuine original two-axis surface selects a
single one of its own two material axes for all raw blowdown singularities,
at all scale sequences. Each singular height has its actual full flat leaf. -/
theorem no_fill_one_true_axis_contains_every_raw_blowdown_singularity
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position):
    let X:=coordinateToEuclidean ∘ s.position
    ∃m:E3,(m=e1 ∨ m=e3) ∧ originalPlaneNormalLimitAtAllScales X (N ∘ X) m ∧
      ∀(a:ℕ→ℝ) (_shrinks:Tendsto a atTop (𝓝 0))
    {l:Ultrafilter ℕ} (_finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) (_origin:(0:E3)∈S)
    (_blowup:∀ z∈S,∀ V∈𝓝 z,∀ B:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (_regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a n • s.position q) p≤B)
    (_hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ n in atTop,∃ p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V)
    (_outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V),
      IsFlatBlowdownPlane A m 0 ∧
        ∀z∈S,z=inner ℝ z m • m ∧ IsFlatBlowdownPlane A m (inner ℝ z m):=by
  let _:=S
  intro X
  have hm:IsEmbeddedMinimalPuncturedTorus M:=⟨s,hs⟩
  have ax:x1Axis⊆M:=by
    rintro _ ⟨t,rfl⟩
    obtain ⟨q,eq⟩:=horizontal t
    rw [←hs];exact ⟨q,congrArg coordinateToEuclidean eq⟩
  have az:x3Axis⊆M:=by
    rintro _ ⟨t,rfl⟩
    obtain ⟨q,eq⟩:=vertical t
    rw [←hs];exact ⟨q,congrArg coordinateToEuclidean eq⟩
  have emb:IsEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding
  let j:s.carrier≃ₜM:=emb.toHomeomorph.trans (Homeomorph.setCongr hs)
  have jp(q:s.carrier):(j q).val=coordinateToEuclidean (s.position q):=rfl
  obtain ⟨d,r,R,rp,rr,atlas,core,target,atR,cofinal⟩:=raw_nonfillable_surface_has_finite_modulus_collar hm hS no
  obtain ⟨sx,sz⟩:=both_actual_axes_individually_separate_round_ideal_windows hm normal hS ax az d rp rr atlas core target atR cofinal
  obtain ⟨k,lim,all⟩:=two_axes_no_fill_one_coordinate_plane_for_every_raw_blowdown s hs normal hS no horizontal vertical
  let m:E3:=EuclideanSpace.single k 1
  have axis:m=e1 ∨ m=e3:=by
    obtain ⟨a,P,L,l,_,sh,_,cl,origin,_,finer,blowup,reg,hits,outside,⟨A⟩,z,sz',norm⟩:=
      raw_two_axis_has_unit_singular_blowdown s horizontal vertical
    have flat:IsFlatBlowdownPlane A m 0:=(all a sh finer A blowup reg hits outside).1
    have clean:=separated_true_axis_windows_force_regular_punctured_central_plane s hs normal hS j jp d rp rr atlas target cofinal core atR finer sh A origin blowup reg hits outside sx sz flat
    have nz:z≠0:=by rintro rfl;simp at norm
    have nonzero:inner ℝ z m≠0:=fun eq=>nz (clean z sz' eq)
    have off:=raw_singular_heights_are_actual_flat_planes s finer sh A blowup reg hits outside cl flat z sz' nz
    have signed:=flat_plane_nonzero_normal_x1_or_x3 paper_unconditional_one_sided_disk_estimate s horizontal vertical a sh finer A blowup reg hits outside
      (paper_blowdown_third_axis_regular s horizontal vertical A.positive sh blowup) nonzero off
    rcases signed with eq|neg|eq|neg
    · exact Or.inl eq
    · have val:=congrArg (fun x:E3=>x 0) neg
      fin_cases k <;> norm_num [m,e1] at val
    · exact Or.inr eq
    · have val:=congrArg (fun x:E3=>x 2) neg
      fin_cases k <;> norm_num [m,e3] at val
  refine ⟨m,axis,lim,?_⟩
  intro a sh l finer P L A origin blowup reg hits outside
  have flat:IsFlatBlowdownPlane A m 0:=(all a sh finer A blowup reg hits outside).1
  have clean:=separated_true_axis_windows_force_regular_punctured_central_plane s hs normal hS j jp d rp rr atlas target cofinal core atR finer sh A origin blowup reg hits outside sx sz flat
  exact ⟨flat,raw_central_plane_regularity_confines_all_singularities_to_true_axis s horizontal vertical finer sh A blowup reg hits outside A.closedL m axis flat clean⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.no_fill_one_true_axis_contains_every_raw_blowdown_singularity
