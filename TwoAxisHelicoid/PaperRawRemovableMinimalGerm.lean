import TwoAxisHelicoid.PaperRawSingularDiskGerm
import TwoAxisHelicoid.PaperRawUniqueRemovableSingularLeaf
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Metric Topology Module InnerProductSpace
open scoped Topology ContDiff

/-- Isothermal coordinates preserve both the tangent plane and the physical
image filter of a regular minimal disk. -/
private theorem isothermal_punctured_minimal_disk_germ
    {X : ℂ → Fin 3 → ℝ} {u : ℂ} (D : Set E3)
    (sm : ContDiffAt ℝ 2 X u) (reg : Injective (fderiv ℝ X u))
    (minimal : ∀ᶠ z in 𝓝 u,coordinateMeanCurvature X z=0)
    (inside : ∀ᶠ z in 𝓝 u,z ≠ u → coordinateToEuclidean (X z) ∈ D) :
    ∃ (Y : ℂ → Fin 3 → ℝ) (v : ℂ), Y v=X u ∧
      (∀ᶠ z in 𝓝 v,(∀ j,HarmonicAt (fun w=>Y w j) z) ∧ ConformalCoordinateDerivatives Y z) ∧
      Injective (fderiv ℝ Y v) ∧ (∀ᶠ z in 𝓝 v,z≠v → coordinateToEuclidean (Y z)∈D) ∧
      (fderiv ℝ Y v).range=(fderiv ℝ X u).range ∧ Filter.map Y (𝓝 v)=Filter.map X (𝓝 u) := by
  obtain ⟨k,ks,_,ski,metric,harmonic,_⟩ := regular_minimal_chart_actual_complex_data sm reg minimal
  let Y := X ∘ k.symm
  have data : ∀ᶠ w in 𝓝 (k u),
      ((∀ j,HarmonicAt (fun z => Y z j) w) ∧ ConformalCoordinateDerivatives Y w) ∧
        Injective (fderiv ℝ Y w) := by
    filter_upwards [harmonic.eventually,metric] with w hw hm
    obtain ⟨c,cp,fac⟩ := hm
    obtain ⟨eq,orth,inj⟩ := conformal_immersion_of_metric_factor _ cp fac
    exact ⟨⟨fun j => hw.comp_CLM (ContinuousLinearMap.proj j),
      (conformalCoordinateDerivatives_iff_dot (hw.1.differentiableAt (by norm_num))).mpr
        ⟨eq,orth⟩⟩,inj⟩
  have iY := data.self_of_nhds.2
  refine ⟨Y,k u,by simp [Y,k.left_inv ks],data.mono (fun _ h=>h.1),iY,?_,?_,?_⟩
  · filter_upwards [(k.tendsto_symm ks).eventually inside,k.open_target.mem_nhds (k.map_source ks)] with z hz hzt
    intro ne
    exact hz (fun e => ne ((k.right_inv hzt).symm.trans (congrArg k e)))
  · apply Submodule.eq_of_le_of_finrank_eq _ ((LinearMap.finrank_range_of_inj iY).trans
        (LinearMap.finrank_range_of_inj reg).symm)
    have sx : DifferentiableAt ℝ X (k.symm (k u)) := by rw [k.left_inv ks]; exact sm.differentiableAt two_ne_zero
    change (fderiv ℝ (X ∘ k.symm) _).range ≤ _
    rw [fderiv_comp _ sx (ski.differentiableAt two_ne_zero),k.left_inv ks]
    rintro _ ⟨t,rfl⟩
    exact ⟨fderiv ℝ k.symm (k u) t,rfl⟩
  · change Filter.map (X ∘ k.symm) (𝓝 (k u))=_
    rw [←Filter.map_map,k.symm_map_nhds_eq ks]

private theorem spatial_germ_le_of_local_image {X Y : ℂ → Fin 3 → ℝ} {u v : ℂ}
    (h : ∀ V ∈ 𝓝 v, ∀ᶠ w in 𝓝 u,X w ∈ Y '' V) : Filter.map X (𝓝 u) ≤ Filter.map Y (𝓝 v) := by
  intro V hv
  have nh : Y ⁻¹' V ∈ 𝓝 v := hv
  exact (h _ nh).mono fun _ ⟨p,hp,eq⟩ => eq ▸ hp

/-- With arbitrary regular minimal parameters the actual Euclidean image
germ and tangent plane at their common center are independent of the
disk, the leaf and the chosen parameters. -/
theorem raw_punctured_regular_minimal_disks_have_unique_physical_germ
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} (finer : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    {x y o : E3} (xr : x ∈ L \ S) (yr : y ∈ L \ S)
    (X Y : ℂ → Fin 3 → ℝ) {u v : ℂ}
    (xc : coordinateToEuclidean (X u)=o) (yc : coordinateToEuclidean (Y v)=o)
    (sx : ContDiffAt ℝ 2 X u) (sy : ContDiffAt ℝ 2 Y v)
    (ix : Injective (fderiv ℝ X u)) (iy : Injective (fderiv ℝ Y v))
    (mx : ∀ᶠ z in 𝓝 u,coordinateMeanCurvature X z=0) (my : ∀ᶠ z in 𝓝 v,coordinateMeanCurvature Y z=0)
    (px : ∀ᶠ z in 𝓝 u,z ≠ u → coordinateToEuclidean (X z) ∈ A.leaf x)
    (py : ∀ᶠ z in 𝓝 v,z ≠ v → coordinateToEuclidean (Y z) ∈ A.leaf y) :
    (fderiv ℝ X u).range=(fderiv ℝ Y v).range ∧ Filter.map X (𝓝 u)=Filter.map Y (𝓝 v) := by
  obtain ⟨F,p,p0,hF,iF,lF,tF,mF⟩ := isothermal_punctured_minimal_disk_germ _ sx ix mx px
  obtain ⟨G,q,q0,hG,iG,lG,tG,mG⟩ := isothermal_punctured_minimal_disk_germ _ sy iy my py
  obtain ⟨tg,fg,gf⟩ := raw_punctured_harmonic_minimal_disks_have_unique_germ finer A regular xr yr F G
    ((congrArg coordinateToEuclidean p0).trans xc) ((congrArg coordinateToEuclidean q0).trans yc)
    hF hG iF iG lF lG
  exact ⟨tF.symm.trans (tg.trans tG),mF.symm.trans
    ((le_antisymm (spatial_germ_le_of_local_image fg) (spatial_germ_le_of_local_image gf)).trans mG)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_punctured_regular_minimal_disks_have_unique_physical_germ
