import TwoAxisHelicoid.PaperEveryRegularPointOfAFlatLevelHasControlledExactOriginalSheetsAcrossAnyCompactPlanarPieceInOnePhysicalWindow
import TwoAxisHelicoid.PaperCompactFamiliesOfPathsThroughUniformLocalSheetWindowsHaveOneSeedThresholdAndOneEventualIndexForEveryPath
import TwoAxisHelicoid.PaperArbitraryPointwiseChosenControlledLiftsGlueIntoOneOriginalMaterialFamily
import TwoAxisHelicoid.PaperTheActualHorizontalProjectionIsALocalChartOnEveryTransverseMaterialSheet
import TwoAxisHelicoid.PaperEveryOriginalSheetInOneFullThinBandAlongARegularPlanePathProjectsTransversely
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace unitInterval

/-- Across a compact family of paths in one regular affine plane, the seed,
the path, and the index can vary together. The family of genuine material
lifts is continuous jointly in time and parameters. -/
theorem a_compact_family_of_regular_flat_paths_allows_a_common_threshold_for_selecting_an_arbitrary_parameter_slice_and_jointly_lifting_from_every_continuous_family_of_low_seeds_on_that_slice
    (s:PaperSurface){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop){S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V→
      surfaceCurvatureScale (fun p=>a i • s.position p) q≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀q:s.carrier,a i • coordinateToEuclidean (s.position q)∉V)
    {m:E3}{c:ℝ}(flat:IsFlatBlowdownPlane A m c)
    {J:Type*}[TopologicalSpace J][CompactSpace J]
    {K:Type*}[TopologicalSpace K][CompactSpace K]
    (β:C(unitInterval×(J×K),E3))(plane:∀t k,inner ℝ (β (t,k)) m=c ∧ β (t,k)∉S):
    let X:=coordinateToEuclidean ∘ s.position
    let Z:=fun i (p:s.carrier)=>a i • X p
    ∀ε>0,∃d>0,∀ᶠ i in (l:Filter ℕ),∀(j:J)(base:C(K,s.carrier))(h₀:K→ℝ),
      (∀k,|h₀ k|<d ∧ Z i (base k)=β (0,(j,k))+h₀ k • m)→
      ∃G:C(unitInterval×K,s.carrier),(∀k,G (0,k)=base k) ∧ ∀t k,
        inner ℝ m (ν (X (G (t,k))))≠0 ∧
        ∃b:ℝ,|b|<ε ∧ Z i (G (t,k))=β (t,(j,k))+b • m:=by
  classical
  intro X Z ε ep
  obtain ⟨nc,unit,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  let N:=ν ∘ X
  let proj:=concentrationPlaneProjection flat.1
  let U:={p:s.carrier|inner ℝ m (N p)≠0}
  obtain ⟨uo,loc⟩:=the_original_physical_projection_is_a_local_homeomorphism_everywhere_its_normal_is_transverse s N nc unit orth flat.1
  let W:={x:E3|inner ℝ x m=c}
  have wc:IsClosed W:=isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have compact:=isCompact_range β.continuous
  obtain ⟨δ,dp,tr⟩:=the_original_normal_is_transverse_throughout_a_uniform_band_over_any_compact_regular_flat_set
    s normal finer A regular hits outside flat compact (by rintro _ ⟨⟨t,k⟩,rfl⟩;exact plane t k)
  let hit:=fun (i:ℕ)(x:E3)(b:ℝ)=>x+b • m∈range (Z i)
  obtain ⟨d,dpos,lifts⟩:=compact_path_families_in_a_regular_physical_region_have_uniform_seeded_height_continuation
    (l:Filter ℕ) β W hit (fun t k=>(plane t k).1) wc (fun t k=>
      each_regular_point_of_a_flat_blowdown_plane_has_a_physical_window_carrying_uniform_true_graphs_from_any_seed_on_any_compact_planar_piece
      s N nc unit orth finer A regular hits outside flat (β (t,k)) (plane t k).1 (plane t k).2)
    (min δ ε) (lt_min dp ep)
  refine ⟨d,dpos,?_⟩
  filter_upwards [lifts,tr] with i all transv
  intro j base h₀ init
  let βj:C(unitInterval×K,E3):=⟨fun w=>β (w.1,(j,w.2)),β.continuous.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))⟩
  let target:C(unitInterval×K,ℂ):=⟨fun z=>(a i)⁻¹ • proj (βj z),(proj.continuous.comp βj.continuous).const_smul ((a i)⁻¹)⟩
  let Q:=fun (k:K)(t:unitInterval)(p:s.carrier)=>∃b:ℝ,|b|<ε ∧ Z i p=βj (t,k)+b • m
  have emb:Topology.IsEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding
  have ze:Topology.IsEmbedding (Z i):=(Homeomorph.smul (Units.mk0 (a i) (A.positive i).ne')).isEmbedding.comp emb
  have path(k:K):∃γ:C(unitInterval,s.carrier),γ 0=base k ∧ ∀t,γ t∈U ∧ (proj ∘ X) (γ t)=target (t,k) ∧ Q k t (γ t):=by
    obtain ⟨h,hz,law⟩:=all (j,k) (h₀ k) (init k).1 ⟨base k,(init k).2⟩
    choose g hg using fun t=>(law t).2
    have cg:Continuous g:=ze.continuous_iff.mpr (by
      have cs:Continuous (fun t:unitInterval=>βj (t,k)+h t • m):=(βj.continuous.comp (continuous_id.prodMk continuous_const)).add (h.continuous.smul continuous_const)
      exact cs.congr fun t=>(hg t).symm)
    refine ⟨⟨g,cg⟩,ze.injective ((hg 0).trans (by rw [hz,(init k).2])),?_⟩
    intro t
    have bound:= (law t).1
    refine ⟨transv (β (t,(j,k))) (mem_range_self (t,(j,k))) (h t) (bound.trans_le (min_le_left _ _)) (g t) (hg t).symm,?_,h t,bound.trans_le (min_le_right _ _),hg t⟩
    have law':=congrArg proj (hg t)
    change proj (a i • X (g t))=proj (βj (t,k)+h t • m) at law'
    rw [map_smul,map_add,map_smul,show proj m=0 from (concentrationPlaneProjection_properties flat.1).2.1,smul_zero,add_zero] at law'
    change proj (X (g t))=(a i)⁻¹ • proj (βj (t,k))
    rw [←law',smul_smul,inv_mul_cancel₀ (A.positive i).ne',one_smul]
  obtain ⟨G,baseG,good⟩:=independently_chosen_controlled_physical_lifts_give_a_continuous_family
    (proj ∘ X) uo loc target base base.continuous Q path
  exact ⟨G,baseG,fun t k=>⟨(good t k).1,(good t k).2.2⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_compact_family_of_regular_flat_paths_allows_a_common_threshold_for_selecting_an_arbitrary_parameter_slice_and_jointly_lifting_from_every_continuous_family_of_low_seeds_on_that_slice
