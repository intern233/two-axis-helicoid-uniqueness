import TwoAxisHelicoid.PaperEveryIdealAngleSeesGivenFlatCentralPlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology Function
open scoped Topology Manifold ContDiff ENNReal

private theorem coordinate_axis_closed_and_positive_scale :
    (IsClosed x1Axis ∧ ∀p∈x1Axis,∀c:ℝ,c • p∈x1Axis) ∧
    (IsClosed x3Axis ∧ ∀p∈x3Axis,∀c:ℝ,c • p∈x3Axis):=by
  have x1:x1Axis={z:E3|z 1=0 ∧ z 2=0}:=by
    ext p;constructor
    · rintro ⟨t,rfl⟩;simp
    · rintro ⟨h1,h2⟩;exact ⟨p 0,by apply PiLp.ext;intro k;fin_cases k <;> simp [h1,h2]⟩
  have x3:x3Axis={z:E3|z 0=0 ∧ z 1=0}:=by
    ext p;constructor
    · rintro ⟨t,rfl⟩;simp
    · rintro ⟨h0,h1⟩;exact ⟨p 2,by apply PiLp.ext;intro k;fin_cases k <;> simp [h0,h1]⟩
  have cl(k:Fin 3):IsClosed {p:E3|p k=0}:=isClosed_eq ((continuous_apply k).comp surfaceCartesianEquiv.continuous) continuous_const
  rw [x1,x3]
  exact ⟨⟨(cl 1).inter (cl 2),fun p hp c=>by simp [hp.1,hp.2]⟩,
    ⟨(cl 0).inter (cl 1),fun p hp c=>by simp [hp.1,hp.2]⟩⟩

/-- End separation by each true axis forces the entire closed central plane
to be regular apart from the origin. This includes points on either axis. -/
theorem separated_true_axis_windows_force_regular_punctured_central_plane
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (j:s.carrier≃ₜM) (jp:∀q,(j q).val=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph M ℂ) {r R:ℝ} (rp:0<r) (rr:r<R)
    (atlas:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (cofinal:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K)
    (core:IsCompact d.sourceᶜ) (atR:Tendsto (fun p:M=>‖d p‖) (cocompact M) (𝓝 r))
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) (shr:Tendsto a atTop (𝓝 0))
    {P L:Set E3} (A:BlowdownRegularAtlas s a l P L) (origin:(0:E3)∈P)
    (blowup:∀x∈P,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉P,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    (sx:RoundEndLineSeparatesAngularWindows d r {p:M|(p:E3)∈x1Axis})
    (sz:RoundEndLineSeparatesAngularWindows d r {p:M|(p:E3)∈x3Axis})
    {m:E3}(flat:IsFlatBlowdownPlane A m 0):∀z∈P,inner ℝ z m=0→z=0:=by
  intro z sing eq
  by_contra zn
  obtain ⟨⟨xc,xs⟩,⟨zc,zs⟩⟩:=coordinate_axis_closed_and_positive_scale
  have all:=every_ideal_window_has_area_at_every_given_central_plane_point s hs normal hS j jp d rp rr atlas target
    cofinal core atR finer shr A origin blowup regular hits outside flat eq
  by_cases nx:z∈x1Axis
  · have off:z∉x3Axis:=by
      rintro ⟨t,et⟩
      obtain ⟨b,eb⟩:=nx
      have e:=eb.trans et.symm
      have at0:=congrArg (fun w:E3=>w 0) e
      change b=0 at at0
      rw [at0] at eb
      apply zn
      rw [←eb]
      apply PiLp.ext;intro i;fin_cases i <;> rfl
    exact two_separated_ideal_windows_rule_out_original_curvature_blowup s j jp d core target atR sz
      zc (fun p hp c _=>zs p hp c) finer A.positive shr zn off all (blowup z sing)
  · exact two_separated_ideal_windows_rule_out_original_curvature_blowup s j jp d core target atR sx
      xc (fun p hp c _=>xs p hp c) finer A.positive shr zn nx all (blowup z sing)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.separated_true_axis_windows_force_regular_punctured_central_plane
