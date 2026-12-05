import TwoAxisHelicoid.PaperNoFiniteSignedSheetCoverageForAnyGivenRealDirectionOnAnyOriginalFiniteRoundEnd
import TwoAxisHelicoid.PaperAllContinuousInjectiveCoordinatesOfTheTrueOpenPolarStripPreserveItsFiniteNodalCounts
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function Metric InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace unitInterval

/-- Finitely many genuine continuous polar sections in the *original
material carrier* cannot cover an ideal real-height window if each
section has only finitely many positive and negative nodal domains.
The domain counts are those of the original closed material strip
intersected with its actual open interior. -/
theorem finite_continuous_injective_real_material_polar_sections_cannot_exhaust_one_ideal_window_of_any_prescribed_physical_level
    (s:PaperSurface){M:Set E3}(hs:s.image=M)(j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3 → E3}(normal:IsGeometricUnitNormalField M N){S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (d:OpenPartialHomeomorph M ℂ){r R:ℝ}(rp:0<r)(rR:r<R)
    (ad:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (cofinal:∀ K : Set M, IsCompact K  →  ∃ t > r, ∀ z : ℂ, r < ‖z‖  →  ‖z‖ < t  →  d.symm z ∉ K)
    (m:E3)(unit:‖m‖=1):
    let X:=coordinateToEuclidean ∘ s.position
    ∃t∈Ioc r R,∀(c:ℝ)(u:ℂ),‖u‖=r → ∀V∈𝓝 u,∀b B:ℝ,r<b → 
    ∀{ι:Type*}[Finite ι](D:ι → ℝ)(G:∀i,unitInterval×Ici (D i) → s.carrier),
    (∀i,ContinuousOn (G i) (openMaterialPolarStrip (D i))) → 
    (∀i,InjOn (G i) (openMaterialPolarStrip (D i))) → 
    (∀i v,v∈ openMaterialPolarStrip (D i) → j (G i v)∈d.source ∧ ‖d (j (G i v))‖<t) → 
    (∀i,let O:={v | c < inner ℝ m (X (G i v))}∩ openMaterialPolarStrip (D i);
        (connectedComponentIn O '' O).Finite) → 
    (∀i,let O:={v | inner ℝ m (X (G i v)) < c}∩ openMaterialPolarStrip (D i);
        (connectedComponentIn O '' O).Finite) → 
    ¬∀p:s.carrier,j p∈d.source → d (j p)∈V → r<‖d (j p)‖ → ‖d (j p)‖< min t b → B<‖X p‖ → inner ℝ m (X p)=c → 
      ∃i,∃v∈ openMaterialPolarStrip (D i),G i v=p:=by
  classical
  intro X
  obtain ⟨t,rt,impossible⟩:=each_prescribed_unit_physical_direction_on_a_genuine_round_end_rules_out_finite_signed_sheet_coverage_of_every_ideal_level_window
    s hs j jp normal hS d rp rR ad target cofinal m unit
  refine ⟨t,rt,?_⟩
  intro c u hu V nv b B rb ι _ D G cg inj loc pos neg exhaust
  choose φ emb rangeφ finite embeddings using (fun i:ι=>each_polar_strip_has_a_plane_parametrization_transporting_its_actual_nodal_counts_and_all_continuous_injective_complex_coordinates (D i))
  let f:=fun i:ι=>d ∘ j ∘ G i ∘ φ i
  have lies(i:ι)(p:Schoenflies.Plane):φ i p∈ openMaterialPolarStrip (D i):=rangeφ i ▸ mem_range_self p
  have innerF(i:ι)(p:Schoenflies.Plane):(d.symm (f i p):E3)=X (G i (φ i p)):=by
    change (d.symm (d (j (G i (φ i p)))):E3)=X (G i (φ i p))
    rw [d.left_inv (loc i _ (lies i p)).1,jp]
    rfl
  apply impossible c u hu V nv b B rb f
  · intro i
    apply embeddings i (d ∘ j ∘ G i)
    · intro v hv
      exact (d.continuousAt (loc i v hv).1).comp_continuousWithinAt (f:=j ∘ G i)
        (j.continuous.continuousAt.comp_continuousWithinAt (cg i v hv))
    · intro x hx y hy eq
      exact inj i hx hy (j.injective (d.injOn (loc i x hx).1 (loc i y hy).1 eq))
  · intro i z hz
    obtain ⟨p,rfl⟩:=hz
    obtain ⟨src,hi⟩:=loc i _ (lies i p)
    exact ⟨((Set.ext_iff.mp target _).mp (d.map_source src)).1,hi⟩
  · intro i
    simp only [innerF]
    exact finite i {v | c < inner ℝ m (X (G i v))} (pos i)
  · intro i
    simp only [innerF]
    exact finite i {v | inner ℝ m (X (G i v))<c} (neg i)
  · intro z zv low cut far eq
    have zg:z∈d.target:=(Set.ext_iff.mp target z).mpr ⟨low,(cut.trans_le (min_le_left _ _)).trans_le rt.2⟩
    let p:=j.symm (d.symm z)
    have jpz:j p=d.symm z:=j.apply_symm_apply _
    have dz:d (j p)=z:=jpz ▸ d.right_inv zg
    have phys:X p=(d.symm z:E3):=(jp p).symm.trans (congrArg Subtype.val jpz)
    obtain ⟨i,v,vi,cover⟩:=exhaust p (jpz ▸ d.map_target zg) (dz ▸ zv) (dz ▸ low) (dz ▸ cut) (phys ▸ far) (phys ▸ eq)
    obtain ⟨q,hq⟩:=show v∈range (φ i) by rwa [rangeφ]
    exact ⟨i,q,show d (j (G i (φ i q)))=z by rw [hq,cover,dz]⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.finite_continuous_injective_real_material_polar_sections_cannot_exhaust_one_ideal_window_of_any_prescribed_physical_level
