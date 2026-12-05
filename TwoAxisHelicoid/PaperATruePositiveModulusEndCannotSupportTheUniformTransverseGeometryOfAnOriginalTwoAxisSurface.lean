import TwoAxisHelicoid.PaperTheFiniteSignedPolarCoverOfTheActualCentralPlaneHasFiniteNodalDomainsOnEveryInteriorSheet
import TwoAxisHelicoid.PaperFiniteContinuousInjectiveRealMaterialPolarSectionsCannotExhaustOneTrueIdealPhysicalLevelWindow
import TwoAxisHelicoid.PaperOneGenuineIdealHeightWindowIsCoveredByTheInteriorsOfAnyExhaustiveSignedPolarSheetSystem
import TwoAxisHelicoid.PaperAllLargeProjectedMaterialRadiiAreInsideEverySpecifiedOriginalRoundCollar
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace Manifold ContDiff unitInterval
/-- On the original two-axis surface, a finite positive inner radius and
the true off-cone limit planes are incompatible. The finite family of genuine
middle sheets covers an entire ideal zero-height window; analyticity of the
same physical height on the same end forbids that coverage. -/
theorem a_positive_modulus_material_end_of_the_original_two_axis_surface_is_incompatible_with_its_actual_axial_tilt_limit
    (s:PaperSurface){M:Set E3}(hs:s.image=M)(j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3}(normal:IsGeometricUnitNormalField M N){S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)(vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {m:E3}(axis:m=e1 ∨ m=e3)(mu:‖m‖=1)
    (tilt:∀κ>0,∀ε>0,∃R>0,∀p:s.carrier,let y:=coordinateToEuclidean (s.position p)
      R≤‖y‖→κ≤‖‖y‖⁻¹ • y-inner ℝ (‖y‖⁻¹ • y) m • m‖→‖N y-m‖<ε ∨ ‖N y+m‖<ε)
    (d:OpenPartialHomeomorph M ℂ){r R:ℝ}(rp:0<r)(rr:r<R)
    (atlas:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)(core:IsCompact d.sourceᶜ)
    (target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})(atR:Tendsto (fun p:M=>‖d p‖) (cocompact M) (𝓝 r))
    (cofinal:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K):False:=by
  let X:=coordinateToEuclidean ∘ s.position
  have normal':IsGeometricUnitNormalField s.image N:=by rwa [hs]
  obtain ⟨u,P,β,tag,line,iso,ker,b0,_,geom,A,ap,make⟩:=
    every_large_true_central_plane_has_a_finite_signed_polar_cover_with_finite_interior_nodal_domains s normal' horizontal vertical axis mu tilt
  have ax:x1Axis⊆M:=by
    rintro _ ⟨a,rfl⟩
    obtain ⟨q,eq⟩:=horizontal a
    have mem:=(j q).property
    rwa [jp,eq] at mem
  have az:x3Axis⊆M:=by
    rintro _ ⟨a,rfl⟩
    obtain ⟨q,eq⟩:=vertical a
    have mem:=(j q).property
    rwa [jp,eq] at mem
  have un:‖u‖=1:=b0 ▸ (geom 0).1
  have perp:inner ℝ m u=0:=b0 ▸ (geom 0).2.1
  have pu:P u=1:=by rw [←b0,(geom 0).2.2];simp
  obtain ⟨mark,V,nv,L,_,captures⟩:=any_exhaustive_signed_polar_family_covers_a_whole_far_actual_zero_height_window_by_its_strictly_interior_parameters
    ⟨s,hs⟩ normal hS ax az tag mu un perp P pu ker β (fun t=>(geom t).2) iso d rp rr atlas core target atR cofinal
  obtain ⟨t,rt,forbid⟩:=finite_continuous_injective_real_material_polar_sections_cannot_exhaust_one_ideal_window_of_any_prescribed_physical_level
    s hs j jp normal hS d rp rr atlas target cofinal m mu
  obtain ⟨W,_,collar⟩:=all_material_points_at_large_projected_radius_lie_in_each_prescribed_original_end_collar d core target atR (fixedNormalProjection m) rt.1
  let B:=max A W
  have ab:A≤B:=le_max_left _ _
  have bp:0<B:=ap.trans_le ab
  obtain ⟨n,g,inj,pr,counts,represent⟩:=make B ab
  let J:=Bool×Fin n
  let graph:=fun i:J=>g i.1 i.2
  have loc(i:J)(v:unitInterval×Ici B):j (graph i v)∈d.source ∧ ‖d (j (graph i v))‖<t:=by
    have qr:fixedNormalProjection m (j (graph i v):E3)=(if i.1 then -((v.2:ℝ) • β v.1) else (v.2:ℝ) • β v.1):=by
      rw [jp];exact pr i.1 i.2 v.1 v.2
    have len:‖fixedNormalProjection m (j (graph i v):E3)‖=(v.2:ℝ):=by
      rw [qr];split <;> simp [norm_smul,(geom v.1).1,Real.norm_of_nonneg (bp.le.trans v.2.2)]
    have far:W≤‖fixedNormalProjection m (j (graph i v):E3)‖:=by rw [len];exact (le_max_right A W).trans v.2.2
    have ok:=collar _ far
    exact ⟨ok.1,ok.2.2⟩
  let gM:=fun b:Bool=>fun i:Fin n=>j ∘ (g b i)
  have all(b:Bool)(v:unitInterval)(ρ:Ici B)(p:M)(zH:inner ℝ m (p:E3)=0)
      (pos:fixedNormalProjection m (p:E3)=(if b then -((ρ:ℝ) • β v) else (ρ:ℝ) • β v)):
      ∃i:Fin n,gM b i (v,ρ)=p:=by
    have eq:X (j.symm p)=(p:E3):=(jp (j.symm p)).symm.trans (congrArg Subtype.val (j.apply_symm_apply p))
    obtain ⟨i,hit⟩:=represent b v ρ (j.symm p) (by change inner ℝ m (X (j.symm p))=0;rwa [eq])
      (by change fixedNormalProjection m (X (j.symm p))=_;rwa [eq])
    exact ⟨i,(congrArg j hit).trans (j.apply_symm_apply p)⟩
  have cap:=captures B gM all
  apply forbid 0 (mark:ℂ) mark.2 V nv t (max L B) rt.1 (fun _:J=>B) (fun i=>graph i)
    (fun i=>(graph i).continuous.continuousOn) (fun i=>(inj i.1 i.2).injOn)
    (fun i v _=>loc i v) (fun i=>(counts i.1 i.2).1) (fun i=>(counts i.1 i.2).2)
  intro p _ inside _ _ far zH
  obtain ⟨b,i,v,ρ,lo,hi,br,found⟩:=cap (j p) inside (by rw [jp];exact far) (by rw [jp];exact zH)
  exact ⟨(b,i),(v,ρ),⟨lo,hi,br⟩,j.injective found⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_positive_modulus_material_end_of_the_original_two_axis_surface_is_incompatible_with_its_actual_axial_tilt_limit
