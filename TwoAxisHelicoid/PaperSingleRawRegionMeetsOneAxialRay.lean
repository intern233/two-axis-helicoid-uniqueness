import TwoAxisHelicoid.PaperDistinctPhysicalAxisRayAngleGap
import TwoAxisHelicoid.PaperActualSingleLeafTransportsAllIdealLabels
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology Function
open scoped Topology Manifold ContDiff

theorem physicalAxisRay_smul (i:Fin 4)(a t:ℝ):a • physicalAxisRay i t=physicalAxisRay i (a*t):=by
  fin_cases i <;> simp only [physicalAxisRay] <;> ext k <;> fin_cases k <;> simp [smul_eq_mul]

/-- A connected regular single-sheet region of any blowdown of an original
unfillable two-axis surface can meet at most one of its four straight
half-axes. No restriction on the plane or the singular set is required. -/
theorem raw_no_fill_connected_single_region_meets_at_most_one_axial_ray
    (s:PaperSurface){M:Set E3}(hs:s.image=M)
    {N:E3→E3}(normal:IsGeometricUnitNormalField M N){S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (ax:x1Axis⊆M)(az:x3Axis⊆M)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(shr:Tendsto a (l:Filter ℕ) (𝓝 0))
    {P L:Set E3}(A:BlowdownRegularAtlas s a l P L){K:Set E3}(connected:IsPreconnected K)
    (reg:K⊆L \ P)(off:∀x∈K,x≠0)
    (regular:∀x∈K,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    (single:∀x∈K,¬HasDoubleNormalSheets s (N ∘ coordinateToEuclidean ∘ s.position) a l P L x)
    (k m:Fin 4){b c:ℝ}(bp:0<b)(cp:0<c)(atb:physicalAxisRay k b∈K)(atc:physicalAxisRay m c∈K): k=m:=by
  let _:=S
  have emb:IsClosedEmbedding (coordinateToEuclidean ∘ s.position):=
    surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  let j:s.carrier≃ₜM:=emb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hs)
  have jp(q:s.carrier):(j q:E3)=coordinateToEuclidean (s.position q):=rfl
  have hm:IsEmbeddedMinimalPuncturedTorus M:=⟨s,hs⟩
  obtain ⟨d,r,R,rp,rr,atlas,core,target,atR,escape⟩:=raw_nonfillable_surface_has_finite_modulus_collar hm hS no
  obtain ⟨lines,ends,mv,limits,inj⟩:=physical_axis_rays_have_injective_ideal_labels hm normal hS ax az
    d rp rr atlas core target atR escape
  let p(i:Fin 4)(t:ℝ)(v:ℕ):=j.symm (lines i (t/a v))
  have loc(i:Fin 4)(t:ℝ)(v:ℕ):a v • coordinateToEuclidean (s.position (p i t v))=physicalAxisRay i t:=by
    rw [←jp,j.apply_symm_apply,mv,physicalAxisRay_smul,mul_comm,div_mul_cancel₀ _ (A.positive v).ne']
  have ray(i:Fin 4)(t:ℝ)(tp:0<t):Tendsto (fun v=>d (j (p i t v))) (l:Filter ℕ) (𝓝 (ends i:ℂ)):=by
    have posLim:Tendsto a (l:Filter ℕ) (𝓝[>] (0:ℝ)):=tendsto_nhdsWithin_iff.mpr ⟨shr,.of_forall A.positive⟩
    have big:Tendsto (fun v=>t/a v) (l:Filter ℕ) atTop:=by
      simpa only [div_eq_mul_inv,Function.comp_def] using (tendsto_inv_nhdsGT_zero.comp posLim).const_mul_atTop tp
    simp only [p,Homeomorph.apply_symm_apply]
    exact (limits i).comp big
  have all:=actual_connected_single_sheet_transports_all_material_ideal_limits s hs j jp normal hS d atlas core rp target atR
    finer shr A connected reg off regular hits outside single atb atc
    (p:=p k b) (q:=p m c) (by simp only [loc];exact tendsto_const_nhds)
    (by simp only [loc];exact tendsto_const_nhds) (ray k b bp)
  exact inj (Subtype.ext (tendsto_nhds_unique all (ray m c cp)))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_no_fill_connected_single_region_meets_at_most_one_axial_ray
