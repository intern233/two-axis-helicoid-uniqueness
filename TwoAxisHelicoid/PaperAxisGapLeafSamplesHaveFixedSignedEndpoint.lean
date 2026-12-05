import TwoAxisHelicoid.PaperEverySingularHeightGapHasOnlySingleLeaves
import TwoAxisHelicoid.PaperSingleRawRegionMeetsOneAxialRay
import TwoAxisHelicoid.PaperIsolatedRawNormalAxisLeaf
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- On a regular leaf whose height lies in a complementary gap, the whole
leaf remains in that gap and is multiplicity one. -/
theorem raw_leaf_at_a_gap_height_cannot_reach_any_singular_height
    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    {N:s.carrier→E3}(nc:Continuous N)(un:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {m:E3}(axis:m=e1 ∨ m=e3)(fp:IsFlatBlowdownPlane A m 0)
    (conf:∀z∈S,z=inner ℝ z m • m ∧ IsFlatBlowdownPlane A m (inner ℝ z m))
    {x:E3}(xl:x∈L)(gap:(inner ℝ x m) • m∉S):
    ∀y∈A.leaf x,(inner ℝ y m) • m∉S ∧ ¬HasDoubleNormalSheets s N a l S L y:=by
  have raw:=raw_entire_gap_single_sheet_with_one_leaf_on_each_connected_subset s horizontal vertical finer shrinks A
    blowup regular hits outside nc un orth axis fp conf
  have eq:=(raw_true_axis_singular_heights_iff_full_flat_levels s horizontal vertical finer shrinks A blowup regular hits outside axis fp conf).2.2.2
  have xr:x∈L\S:=⟨xl,(raw.1 x ⟨xl,gap⟩).1⟩
  intro y hy
  have rem:(inner ℝ y m) • m∉S:=by
    intro sy
    have fy:=(eq _).mp sy
    rcases lt_trichotomy (inner ℝ x m) (inner ℝ y m) with lo|same|hi
    · have above:=regular_leaf_strictly_above_flat_plane A (flat_plane_neg_normal A fy) xr
        (by rw [inner_neg_right];linarith) y hy
      rw [inner_neg_right] at above;exact lt_irrefl _ above
    · exact gap (same ▸ sy)
    · exact lt_irrefl _ (regular_leaf_strictly_above_flat_plane A fy xr hi y hy)
  exact ⟨rem,(raw.1 y ⟨(A.leaf_subset_regular xr hy).1,rem⟩).2⟩

/-- All material samples over the entire leaf through a regular signed axis
point converge to that same signed physical ray's fixed ideal endpoint.
The four endpoints are chosen before any blowdown scale or atlas. -/
theorem every_axis_gap_leaf_has_its_fixed_material_ray_endpoint
    (s:PaperSurface){M:Set E3}(hs:s.image=M)(j:s.carrier≃ₜM)
    (jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3}(normal:IsGeometricUnitNormalField M N){S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position)
    (d:OpenPartialHomeomorph M ℂ)(hd:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (core:IsCompact d.sourceᶜ){r R:ℝ}(rp:0<r)(rr:r<R)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (lim:Tendsto (fun p:M=>‖d p‖) (cocompact M) (𝓝 r))
    (escape:∀ K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K)
    :∃ends:Fin 4→RoundEndIdealCircle r,Injective ends ∧
    ∀{a:ℕ→ℝ} {l:Ultrafilter ℕ} (_finer:(l:Filter ℕ)≤atTop)
    (_shrinks:Tendsto a atTop (𝓝 0)) {P L:Set E3} (A:BlowdownRegularAtlas s a l P L)
    (_blowup : ∀ x ∈ P, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (_regular:∀ x∉P,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (_hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (_outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (m:E3)(_axis:m=e1∨m=e3)(_fp:IsFlatBlowdownPlane A m 0)
    (_conf:∀z∈P,z=inner ℝ z m • m ∧ IsFlatBlowdownPlane A m (inner ℝ z m))
    (k:Fin 4)(b:ℝ),0<b→(inner ℝ (physicalAxisRay k b) m) • m∉P→
    ∀x∈A.leaf (physicalAxisRay k b),∀q:ℕ→s.carrier,
      Tendsto (fun i=>a i • coordinateToEuclidean (s.position (q i))) (l:Filter ℕ) (𝓝 x) →
      Tendsto (fun i=>d (j (q i))) (l:Filter ℕ) (𝓝 (ends k:ℂ)):=by
  let _:=S
  have ax:x1Axis⊆M:=by rintro _ ⟨t,rfl⟩;obtain ⟨p,hp⟩:=horizontal t;exact hs ▸ ⟨p,congrArg coordinateToEuclidean hp⟩
  have az:x3Axis⊆M:=by rintro _ ⟨t,rfl⟩;obtain ⟨p,hp⟩:=vertical t;exact hs ▸ ⟨p,congrArg coordinateToEuclidean hp⟩
  obtain ⟨lines,ends,mv,limits,inj⟩:=physical_axis_rays_have_injective_ideal_labels ⟨s,hs⟩ normal hS ax az
    d rp rr hd core target lim escape
  refine ⟨ends,inj,?_⟩
  intro a l finer shrinks P L A blowup regular hits outside m axis fp conf k b bp gap x hx q hit
  let shr:=shrinks.mono_left finer
  let p(i:Fin 4)(t:ℝ)(v:ℕ):=j.symm (lines i (t/a v))
  have loc(i:Fin 4)(t:ℝ)(v:ℕ):a v • coordinateToEuclidean (s.position (p i t v))=physicalAxisRay i t:=by
    rw [←jp,j.apply_symm_apply,mv,physicalAxisRay_smul,mul_comm,div_mul_cancel₀ _ (A.positive v).ne']
  have ray(i:Fin 4)(t:ℝ)(tp:0<t):Tendsto (fun v=>d (j (p i t v))) (l:Filter ℕ) (𝓝 (ends i:ℂ)):=by
    have posLim:Tendsto a (l:Filter ℕ) (𝓝[>] (0:ℝ)):=tendsto_nhdsWithin_iff.mpr ⟨shr,.of_forall A.positive⟩
    have big:Tendsto (fun v=>t/a v) (l:Filter ℕ) atTop:=by
      simpa only [div_eq_mul_inv,Function.comp_def] using (tendsto_inv_nhdsGT_zero.comp posLim).const_mul_atTop tp
    simp only [p,Homeomorph.apply_symm_apply]
    exact (limits i).comp big
  let w:=physicalAxisRay k b
  have present:w∈L:=by
    by_contra miss
    obtain ⟨V,near,ev⟩:=outside w miss
    obtain ⟨i,away⟩:=ev.exists
    exact away (p k b i) (loc k b i ▸ mem_of_mem_nhds near)
  have wr:w∈L\P:=⟨present,fun sw=>gap ((conf w sw).1 ▸ sw)⟩
  obtain ⟨nc,un,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  have one:=raw_leaf_at_a_gap_height_cannot_reach_any_singular_height s horizontal vertical finer shrinks A
    blowup regular hits outside nc un orth axis fp conf present gap
  have org:=paper_two_axis_blowdown_singular_origin s horizontal vertical a A.positive shrinks regular
  apply actual_connected_single_sheet_transports_all_material_ideal_limits s hs j jp normal hS d hd core rp target lim
    finer shr A (A.leaf_isConnected w).isPreconnected (A.leaf_subset_regular wr)
    (fun z hz zero=>(A.leaf_subset_regular wr hz).2 (zero ▸ org)) (fun z hz=>regular z (A.leaf_subset_regular wr hz).2)
    hits outside (fun z hz=>(one z hz).2) (A.mem_leaf_self w) hx (p:=p k b) (q:=q) _ hit (ray k b bp)
  simp only [loc];exact tendsto_const_nhds
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_leaf_at_a_gap_height_cannot_reach_any_singular_height
#print axioms TwoAxisHelicoid.Paper.every_axis_gap_leaf_has_its_fixed_material_ray_endpoint
