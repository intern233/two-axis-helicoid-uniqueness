import TwoAxisHelicoid.PaperTheCentralPlaneAndEveryPhysicalConcentrationLevelOfEveryUnmarkedBlowdownHaveUnboundedGenuineMaterialMultiplicity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace
/-- Moving affine slabs on one sequence of original rings determine a
central plane on each specified genuine blowdown of the rings. The actual
offsets tend to zero along its filter, with no bound on the input offsets. -/
theorem shrinking_original_affine_slabs_force_a_central_planar_shell_and_zero_offsets_in_the_same_blowdown
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (reg:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {v:ℕ→E3}{c e:ℕ→ℝ}(vu:∀ᶠ i in (l:Filter ℕ),‖v i‖=1)(ez:Tendsto e (l:Filter ℕ) (𝓝 0))
    (slab:∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,let y:=a i • coordinateToEuclidean (s.position p)
      1/3<‖y‖→‖y‖<3→|inner ℝ y (v i)-c i|≤e i):
    ∃n:E3,‖n‖=1 ∧ Tendsto v (l:Filter ℕ) (𝓝 n) ∧ Tendsto c (l:Filter ℕ) (𝓝 0) ∧
      ∀x∈L,1/3<‖x‖→‖x‖<3→inner ℝ x n=0:=by
  let Y:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
  have uv:∀ᶠ i in (l:Filter ℕ),v i∈sphere (0:E3) 1:=vu.mono fun _ h=>mem_sphere_zero_iff_norm.mpr h
  obtain ⟨n,hn,ax⟩:=(isCompact_sphere (0:E3) 1).ultrafilter_le_nhds' (l.map v) uv
  have axes:Tendsto v (l:Filter ℕ) (𝓝 n):=ax
  let U:Set E3:={z|1/3<‖z‖ ∧ ‖z‖<3}
  have op:IsOpen U:=(isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have offsetAt (x:E3)(xl:x∈L)(xu:x∈U):Tendsto c (l:Filter ℕ) (𝓝 (inner ℝ x n)):=by
    obtain ⟨p,cp⟩:=local_set_hits_have_full_converging_selection Y (hits x xl)
    have px:=cp.mono_left finer
    let h(i):=inner ℝ (Y i (p i)) (v i)
    have dz:Tendsto (fun i=>h i-c i) (l:Filter ℕ) (𝓝 0):=by
      apply squeeze_zero_norm' _ ez
      filter_upwards [px.eventually (op.mem_nhds xu),slab] with i pi thin
      exact thin (p i) pi.1 pi.2
    have ht:Tendsto h (l:Filter ℕ) (𝓝 (inner ℝ x n)):=px.inner axes
    simpa only [sub_sub_cancel,sub_zero] using ht.sub dz
  obtain ⟨m,J,mu,_,central,mass,_⟩:=every_actual_blowdown_of_an_arbitrary_original_surface_has_a_central_plane_of_unbounded_material_multiplicity_and_closed_parallel_concentration_levels
    s finer sh A blow reg hits outside
  let b:=concentrationPlaneInclusion mu (1:ℂ)
  have ub:‖b‖=1:=by simpa only [norm_one] using (concentrationPlaneProjection_properties mu).2.2.2 (1:ℂ)
  have ort:inner ℝ b m=0:=(normalReferencePlane_mem m _).mp ((normalReferencePlaneCoordinates mu) (1:ℂ)).property
  have support(z:E3)(h:inner ℝ z m=0):z∈L:=by
    apply actual_concentration_point_mem_limit finer outside
    rw [mass]
    change inner ℝ z m∈J
    rwa [h]
  have bu:b∈U:=by change 1/3<‖b‖ ∧ ‖b‖<3;rw [ub];norm_num
  have nu: -b∈U:=by change 1/3<‖-b‖ ∧ ‖-b‖<3;rwa [norm_neg]
  have cb:=offsetAt b (support b ort) bu
  have eq:=tendsto_nhds_unique cb (offsetAt (-b) (support _ (by rw [inner_neg_left,ort,neg_zero])) nu)
  rw [inner_neg_left] at eq
  have level:inner ℝ b n=0:=by linarith
  rw [level] at cb
  exact ⟨n,mem_sphere_zero_iff_norm.mp hn,axes,cb,fun x xl lo hi=>tendsto_nhds_unique (offsetAt x xl ⟨lo,hi⟩) cb⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.shrinking_original_affine_slabs_force_a_central_planar_shell_and_zero_offsets_in_the_same_blowdown
