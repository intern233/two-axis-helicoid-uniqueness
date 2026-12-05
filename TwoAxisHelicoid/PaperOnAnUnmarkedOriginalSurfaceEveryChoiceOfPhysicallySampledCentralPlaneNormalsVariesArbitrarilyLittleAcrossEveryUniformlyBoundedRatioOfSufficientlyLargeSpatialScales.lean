import TwoAxisHelicoid.PaperOnAnyOriginalBlowdownAllPhysicalUnitNormalClustersSampledAtUniformlyComparableScalesCoincideUpToSignWithItsOwnTrueCentralDirection

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- Uniform slow variation of the unoriented physical plane. This is an
all-scales statement for two independently chosen accurate sampling families. -/
theorem any_two_real_material_central_plane_normal_choices_are_uniformly_close_up_to_sign_across_every_compact_ratio_band_at_all_sufficiently_large_observation_scales
    (s:PaperSurface) {N:E3→E3} (normal:IsGeometricUnitNormalField s.image N) {u v:ℝ→E3}
    (U:SamplesOriginalCentralPlanesAtVanishingScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) u)
    (V:SamplesOriginalCentralPlanesAtVanishingScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) v)
    {lo hi ε:ℝ} (lp:0<lo) (ep:0<ε):
    ∃δ>0,∀a∈Ioo (0:ℝ) δ,∀b>0,b/a∈Icc lo hi → ‖u a-v b‖<ε ∨ ‖u a+v b‖<ε := by
  by_contra! bad
  let e(i:ℕ):ℝ := 1/((i:ℝ)+1)
  have ep'(i:ℕ):0<e i := by dsimp [e]; positivity
  choose a ab b bp band minus plus using fun i:ℕ=>bad (e i) (ep' i)
  have ap(i:ℕ):0<a i := (ab i).1
  have ez : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have sh : Tendsto a atTop (𝓝 0) := squeeze_zero (fun i=>(ap i).le) (fun i=>(ab i).2.le) ez
  obtain ⟨f,inc,⟨D⟩⟩ := exists_raw_end_limit_on_subsequence s a ap sh
  let u₀ := fun i=>u (a (f i))
  let v₀ := fun i=>v (b (f i))
  have ca : ∀ᶠ i in (D.l:Filter ℕ),u₀ i∈sphere (0:E3) 1 := .of_forall (fun i=>by change dist (u (a (f i))) 0=1; rw [dist_zero_right,U.1])
  have cb : ∀ᶠ i in (D.l:Filter ℕ),v₀ i∈sphere (0:E3) 1 := .of_forall (fun i=>by change dist (v (b (f i))) 0=1; rw [dist_zero_right,V.1])
  obtain ⟨n,_,nlim⟩ := (isCompact_sphere (0:E3) 1).ultrafilter_le_nhds' (D.l.map u₀) ca
  obtain ⟨m,_,mlim⟩ := (isCompact_sphere (0:E3) 1).ultrafilter_le_nhds' (D.l.map v₀) cb
  have nc : Tendsto u₀ (D.l:Filter ℕ) (𝓝 n) := nlim
  have mc : Tendsto v₀ (D.l:Filter ℕ) (𝓝 m) := mlim
  let q:=fun i=>b (f i)/a (f i)
  have cq : ∀ᶠ i in (D.l:Filter ℕ),q i∈Icc lo hi := .of_forall (fun i=>band (f i))
  obtain ⟨k,kh,klim⟩ := isCompact_Icc.ultrafilter_le_nhds' (D.l.map q) cq
  have kr : Tendsto q (D.l:Filter ℕ) (𝓝 k) := klim
  have fn := D.every_cluster_of_the_moving_sampled_unit_normals_of_an_unmarked_original_surface_gives_its_actual_central_plane normal U nc
  have fm := D.the_cluster_plane_direction_detected_by_real_material_at_any_comparable_scale_is_an_actual_central_plane_of_this_same_blowdown (b:=b ∘ f) normal V (fun i=>bp (f i)) (lp.trans_le kh.1) kr mc
  rcases flat_blowdown_planes_parallel paper_unconditional_one_sided_disk_estimate s _ D.shrinks D.finer D.atlas D.singular D.regular D.hits D.outside fn fm with eq|eq
  · have decay : Tendsto (fun i=>‖u₀ i-v₀ i‖) (D.l:Filter ℕ) (𝓝 0) := by simpa only [eq,sub_self,norm_zero] using (nc.sub mc).norm
    obtain ⟨i,h⟩ := (decay.eventually_lt_const ep).exists
    exact h.not_ge (minus (f i))
  · have decay : Tendsto (fun i=>‖u₀ i+v₀ i‖) (D.l:Filter ℕ) (𝓝 0) := by simpa only [eq,neg_add_cancel,norm_zero] using (nc.add mc).norm
    obtain ⟨i,h⟩ := (decay.eventually_lt_const ep).exists
    exact h.not_ge (plus (f i))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_two_real_material_central_plane_normal_choices_are_uniformly_close_up_to_sign_across_every_compact_ratio_band_at_all_sufficiently_large_observation_scales
