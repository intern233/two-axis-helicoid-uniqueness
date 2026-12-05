import TwoAxisHelicoid.PaperOriginalCoreOrPuncturedFlatPlaneWithConicalSingularities
import TwoAxisHelicoid.PaperTrueDetachedDiskSeparatesEntireOriginalGenusCore
import TwoAxisHelicoid.PaperDetachedCentralDisksWithFixedLimitingNormal
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- In the noncore alternative, the central punctured flat leaf has
arbitrarily large separating material disks reaching across its singular
origin. All points of each original genus component lie strictly on one side
of the same genuine graph. No normal, sheet or asymptotic data are supplied. -/
theorem original_core_or_actual_separating_flat_graphs_across_singular_origin
    (s:PaperSurface)(core:s.carrier):
    let X:=coordinateToEuclidean ∘ s.position
    (∃ε>0,∃B>0,∀R:ℝ,B≤R→∀q:s.carrier,‖X q‖<ε*R→q∈connectedComponentIn (X ⁻¹' ball 0 R) core) ∨
      ∃(N:E3→E3)(n:E3)(a:ℕ→ℝ),IsGeometricUnitNormalField s.image N ∧ ‖n‖=1 ∧ (∀k,0<a k) ∧
        Tendsto a atTop (𝓝 0) ∧ ∃B:OneSidedCentralRawBlowdown s a n,
        (∃σ>0,∀z∈B.P,inner ℝ z n≤ -σ*‖z‖) ∧
        (∀x:E3,x≠0→inner ℝ x n=0→x∈B.L\B.P ∧ B.atlas.leaf x={y:E3|inner ℝ y n=0}\{0}) ∧
        (∀K:Set E3,IsCompact K→(∀x∈K,x≠0 ∧ 0≤ inner ℝ x n)→∀ε>0,∃ρ>0,
          ∀ᶠ i:ℕ in atTop,∀q:s.carrier,∀z∈K,dist (a i • X q) z<ρ→
            ‖N (X q)-n‖<ε ∨ ‖N (X q)+n‖<ε) ∧
        ∀A T ε:ℝ,0<ε→A+ε≤T→∀ᶠ i:ℕ in atTop,let Y:=fun w=>a i • X w
          ∃D:DetachedFlatMaterialDisk Y (N ∘ X) core A T ε,
            (‖N (X D.p)-n‖<ε ∨ ‖N (X D.p)+n‖<ε) ∧
            let m:=N (X D.p)
            let V:=connectedComponentIn (Y ⁻¹' ball 0 A) core
            let H:=fun q=>inner ℝ (Y q-Y (D.chart (fixedNormalProjection m (Y q-Y D.p)))) m
            (∀q∈V,0 < H q) ∨ (∀q∈V,H q<0):=by
  intro X
  rcases original_core_connectivity_or_one_sided_central_material_blowdown s core with yes|⟨n,b,unit,bp,shr,collapse,detached,_,curv⟩
  · exact Or.inl yes
  right
  obtain ⟨N,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  obtain ⟨f,inc,⟨B⟩⟩:=extract_one_sided_central_raw_blowdown s core b bp shr unit collapse detached curv
  obtain ⟨cone,_,plane⟩:=B.singular_cone_and_entire_punctured_central_leaf (shr.comp inc.tendsto_atTop)
  have all:=full_sequence_physical_gauss_near_compact_punctured_upper_halfspace s core normal b bp shr unit collapse detached curv
  have disks:=detached_marks_at_the_origin_give_genuine_whole_material_disks s core normal b bp shr (detached 0 (inner_zero_left _))
  have un:∀w:s.carrier,‖N (X w)‖=1:=fun w=>normal.unit _ ⟨w,rfl⟩
  have aligned:=detached_material_disks_across_origin_align_with_fixed_flat_plane (fun i w=>b i • X w) (N ∘ X) core un all disks
  refine ⟨N,n,b ∘ f,normal,unit,(fun _=>bp _),shr.comp inc.tendsto_atTop,B,cone,plane,?_,?_⟩
  · intro K ck region ε ep
    obtain ⟨ρ,rp,ctrl⟩:=all K ck region ε ep
    exact ⟨ρ,rp,inc.tendsto_atTop.eventually ctrl⟩
  · intro A T ε ep wide
    filter_upwards [inc.tendsto_atTop.eventually (aligned A T ε ep)] with i row
    obtain ⟨D,hD⟩:=row
    refine ⟨D,hD,D.core_on_one_strict_side ?_ ?_ (un _) wide⟩
    · exact (Homeomorph.smulOfNeZero (b (f i)) (bp (f i)).ne').injective.comp (surfaceCartesianEquiv.symm.injective.comp s.closedEmbedding.injective)
    · exact (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous).const_smul (b (f i))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_core_or_actual_separating_flat_graphs_across_singular_origin

