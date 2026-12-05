import TwoAxisHelicoid.PaperActualThirdHalfturnFreeIdealAction
import TwoAxisHelicoid.PaperNonzeroMaterialSamplesHaveRoundIdealLabels
import TwoAxisHelicoid.PaperActualSingleLeafTransportsAllIdealLabels
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology Function
open scoped Topology Manifold ContDiff
/-- Every connected nonzero single-sheet regular region in an original
no-fill blowdown misses its third-axis half-turn, even if the region
crosses hemispheres or has unbounded extent. -/
theorem raw_no_fill_connected_single_region_disjoint_third_halfturn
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
    : Disjoint K (halfTurnY_E3 '' K):=by
  let _:=S
  have emb:IsClosedEmbedding (coordinateToEuclidean ∘ s.position):=
    surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  let j:s.carrier≃ₜM:=emb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hs)
  have jp(q:s.carrier):(j q:E3)=coordinateToEuclidean (s.position q):=rfl
  have hm:IsEmbeddedMinimalPuncturedTorus M:=⟨s,hs⟩
  obtain ⟨d,r,R,rp,rr,atlas,core,target,atR,escape⟩:=raw_nonfillable_surface_has_finite_modulus_collar hm hS no
  obtain ⟨h,B,act,free,angle⟩:=actual_third_halfturn_moves_every_round_ideal_label hm normal hS ax az
    d rp rr atlas core target atR escape
  apply Set.disjoint_left.mpr
  rintro _ hy ⟨x,hx,rfl⟩
  let Q:=A.patches x (reg hx)
  let p:=fun i=>Q.parameter i 0
  let γ:=fun i=>j (p i)
  let q:=fun i=>j.symm (h (γ i))
  have px:Tendsto (fun i=>a i • coordinateToEuclidean (s.position (p i))) (l:Filter ℕ) (𝓝 x):=by
    have z0:(0:ℂ)∈ball 0 (1/4096):=mem_ball_self (by norm_num)
    rw [←Q.center]
    convert coordinateToEuclidean.continuous.continuousAt.tendsto.comp (Q.values.tendsto_at z0) using 1
    funext i;exact (map_smul coordinateToEuclidean (a i) (s.position (p i))).symm
  have hitt:Tendsto (fun i=>a i • (γ i:E3)) (l:Filter ℕ) (𝓝 x):=px
  have far:=nonzero_spatial_blowdown_samples_tendsto_cocompact A.positive shr (off x hx) hitt
  obtain ⟨u,read⟩:=escaping_material_ultrafilter_has_round_ideal_label d atR l γ far
  have qpos(i:ℕ):a i • coordinateToEuclidean (s.position (q i))=halfTurnY_E3 (a i • (γ i:E3)):=by
    rw [←jp]
    simp only [q,Homeomorph.apply_symm_apply,act,map_smul]
  have qy:Tendsto (fun i=>a i • coordinateToEuclidean (s.position (q i))) (l:Filter ℕ) (𝓝 (halfTurnY_E3 x)):=by
    simp only [qpos]
    exact halfTurnY_E3.continuous.continuousAt.tendsto.comp hitt
  have same:=actual_connected_single_sheet_transports_all_material_ideal_limits s hs j jp normal hS
    d atlas core rp target atR finer shr A connected reg off regular hits outside single hx hy px qy read
  have diff:Tendsto (fun i=>d (j (q i))) (l:Filter ℕ) (𝓝 (B u:ℂ)):=by
    simp only [q,Homeomorph.apply_symm_apply]
    exact angle (l:Filter ℕ) γ far u read
  exact free u (Subtype.ext (tendsto_nhds_unique diff same))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_no_fill_connected_single_region_disjoint_third_halfturn
