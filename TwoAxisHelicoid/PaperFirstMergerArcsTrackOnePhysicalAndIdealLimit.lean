import TwoAxisHelicoid.PaperTrueFirstMergerHasArbitrarilyShortSphereCrossingArcs
import TwoAxisHelicoid.PaperFirstMergerBlowdownCarriesTrueNormalizedMarks
import TwoAxisHelicoid.PaperNonzeroMaterialSamplesHaveRoundIdealLabels
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology NNReal

/-- Even if the limiting attachment is curvature singular, both open
subcritical sides and arbitrarily short crossing arcs share one fixed
angular limit of the real material end on the original blowdown filter. -/
theorem FirstMergerRawBlowdown.short_crossing_arcs_carry_one_actual_ideal_point
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {M:Set E3}(j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph M ℂ)(compact:IsCompact d.sourceᶜ){r:ℝ}
    (rad:Tendsto (fun p:M=>‖d p‖) (cocompact M) (𝓝 r)):
    let Y:=fun (i:ℕ)(q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    ∃u:RoundEndIdealCircle r,Tendsto (fun i=>d (j (D.marks.attach i))) (D.l:Filter ℕ) (𝓝 (u:ℂ)) ∧
      ∀U∈𝓝 D.x,∀V∈𝓝 (u:ℂ),∀ε:ℝ≥0,0<ε→∀ᶠ i in (D.l:Filter ℕ),
        let B:=(Y i) ⁻¹' ball 0 1
        let C:=connectedComponentIn B core
        ∃γ:unitInterval→s.carrier,Continuous γ ∧ γ 0∈C ∧ γ 1∈B\closure C ∧
          (∀t,Y i (γ t)∈U ∧ j (γ t)∈d.source ∧ d (j (γ t))∈V) ∧ LipschitzWith ε (Y i ∘ γ) ∧ ∃t,‖Y i (γ t)‖=1:=by
  intro Y
  let z:=fun i=>j (D.marks.attach i)
  have far:Tendsto z (D.l:Filter ℕ) (cocompact M):=by
    apply nonzero_spatial_blowdown_samples_tendsto_cocompact D.marks.positive (D.marks.shrinks.mono_left D.finer)
      (x:=D.x) (by intro eq;have h:=D.xunit;rw [eq,norm_zero] at h;norm_num at h)
    simpa only [z,jp] using D.converges.mono_left D.finer
  obtain ⟨u,lim⟩:=escaping_material_ultrafilter_has_round_ideal_label d rad D.l z far
  refine ⟨u,lim,?_⟩
  intro U un V vn ε ep
  have inside:∀ᶠ i in (D.l:Filter ℕ),z i∈d.source:=by
    apply far.eventually
    change d.source ∈ cocompact M
    simpa only [compl_compl] using compact.compl_mem_cocompact
  filter_upwards [inside,(D.converges.mono_left D.finer).eventually (interior_mem_nhds.mpr un),
    lim.eventually (interior_mem_nhds.mpr vn)] with i active xu uv
  let W:=(Y i) ⁻¹' interior U ∩ j ⁻¹' d.source ∩ (d ∘ j) ⁻¹' interior V
  have ct:Continuous (Y i):=(continuous_const (y:=a i)).smul (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous)
  have dom: j ⁻¹' d.source∈𝓝 (D.marks.attach i):=j.continuous.continuousAt.preimage_mem_nhds (d.open_source.mem_nhds active)
  change j (D.marks.attach i) ∈ d.source at active
  have dj : ContinuousAt (d ∘ j) (D.marks.attach i) := (d.continuousAt active).comp j.continuous.continuousAt
  have near:W∈𝓝 (D.marks.attach i):=inter_mem (inter_mem (ct.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds xu)) dom)
    (dj.preimage_mem_nhds (isOpen_interior.mem_nhds uv))
  obtain ⟨γ,cc,left,right,stays,short,cross⟩:=D.marks.arbitrarily_short_original_arcs_that_must_reach_first_sphere i near ε ep
  exact ⟨γ,cc,left,right,fun t=>⟨interior_subset (stays t).1.1,(stays t).1.2,interior_subset (stays t).2⟩,short,cross⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.short_crossing_arcs_carry_one_actual_ideal_point

