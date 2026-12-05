import TwoAxisHelicoid.PaperConnectedMaterialLabelsAtConfinedDisks
import TwoAxisHelicoid.PaperNonzeroMaterialSamplesHaveRoundIdealLabels
import TwoAxisHelicoid.PaperOriginalSingularDiskComponent
import TwoAxisHelicoid.PaperRawCompactSpatialHeightGap
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology

/-- At each nonzero genuine curvature singularity all original material
ideal limits form one nonempty compact connected subset of the ideal circle.
Neither a symmetry nor an assumption on the other singularities is needed. -/
theorem raw_nonzero_singular_point_has_compact_connected_material_ideal_fiber
    (s:PaperSurface){M:Set E3}(j:s.carrier≃ₜM)
    (jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph M ℂ)(core:IsCompact d.sourceᶜ)
    {r:ℝ}(rad:Tendsto (fun p:M=>‖d p‖) (cocompact M) (𝓝 r))
    (a:ℕ→ℝ)(ap:∀i,0<a i)(shr:Tendsto a atTop (𝓝 0))
    (l:Ultrafilter ℕ)(fine:(l:Filter ℕ)≤atTop){z:E3}(nz:z≠0)
    (sing:∀U∈𝓝 z,∀C:ℝ,∀ᶠ i in atTop,∃q:s.carrier,
      a i • coordinateToEuclidean (s.position q)∈U ∧ C<surfaceCurvatureScale (fun w=>a i • s.position w) q):
    let F:=materialLimitFiber l (fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)) (d ∘ j) z
    IsCompact F ∧ IsConnected F ∧ F⊆sphere 0 r:=by
  intro F
  obtain ⟨_,one,_,_⟩:=(sing univ univ_mem 0).exists
  let : Nonempty s.carrier:=⟨one⟩
  let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
  have labels(q:ℕ→s.carrier)(qz:Tendsto (fun i=>X i (q i)) (l:Filter ℕ) (𝓝 z)):
      ∃u:RoundEndIdealCircle r,Tendsto (fun i=>d (j (q i))) (l:Filter ℕ) (𝓝 (u:ℂ)):=by
    have cv:Tendsto (fun i=>a i • (j (q i):E3)) (l:Filter ℕ) (𝓝 z):=by simpa only [jp] using qz
    have far:=nonzero_spatial_blowdown_samples_tendsto_cocompact ap (shr.mono_left fine) nz cv
    exact escaping_material_ultrafilter_has_round_ideal_label d rad l (j ∘ q) far
  have round:F⊆sphere 0 r:=by
    rintro v ⟨q,qz,qv⟩
    obtain ⟨u,lu⟩:=labels q qz
    exact mem_sphere_zero_iff_norm.mpr ((congrArg (fun c:ℂ=>‖c‖) (tendsto_nhds_unique qv lu)).trans u.property)
  have closed:IsClosed F:=material_limit_fiber_is_closed l fine X (d ∘ j) z
  refine ⟨(isCompact_sphere _ _).of_isClosed_subset closed round,?_,round⟩
  apply material_limit_fiber_connected_of_confined_pieces l fine X (d ∘ j) z
  · intro q qz;obtain ⟨u,lu⟩:=labels q qz;exact ⟨(u:ℂ),lu⟩
  · intro b bp
    filter_upwards [fine (sing (ball z b) (ball_mem_nhds _ bp) 0)] with i h
    obtain ⟨q,near,_⟩:=h;exact ⟨q,near⟩
  · intro R rp
    have zn:0<‖z‖:=norm_pos_iff.mpr nz
    let b:=min R (‖z‖/2)
    have bp:0<b:=lt_min rp (half_pos zn)
    have br:b≤R:=min_le_left _ _
    have bz:b≤‖z‖/2:=min_le_right _ _
    obtain ⟨ε,ep,_,cut⟩:=raw_singular_samples_in_one_original_disk
    refine ⟨ε*b,mul_pos ep bp,?_⟩
    have source:IsCompact (j ⁻¹' d.sourceᶜ):=j.isProperMap.isCompact_preimage core
    have off:(0:E3)∉closedBall z b:=by
      intro near
      have bad:‖z‖≤b:=by simpa only [mem_closedBall,dist_zero_left] using near
      linarith
    have away:=raw_compact_region_away_origin_avoids_original_core (s:=s) shr (isCompact_closedBall z b) off source
    filter_upwards [fine (cut s ap shr z nz sing b bp bz),fine away] with i layer clean
    obtain ⟨t,room,seed,_,_,oneDisk⟩:=layer
    let D:=connectedComponentIn ((X i) ⁻¹' ball z t) seed
    have eq:coordinateToEuclidean ∘ (fun q=>a i • s.position q)=X i:=funext fun q=>map_smul _ _ _
    rw [eq] at oneDisk
    have sub(w:s.carrier)(hw:w∈D):X i w∈ball z b:=
      ball_subset_ball room.2.le (connectedComponentIn_subset ((X i) ⁻¹' ball z t) seed hw)
    have cont:ContinuousOn (d ∘ j) D:=d.continuousOn.comp j.continuous.continuousOn
      (fun w hw=>Classical.byContradiction (clean w (ball_subset_closedBall (sub w hw))))
    intro p q pin qin
    have incp:p∈D:=oneDisk p pin
    have incq:q∈D:=oneDisk q qin
    refine ⟨(d ∘ j) '' D,isPreconnected_connectedComponentIn.image _ cont,mem_image_of_mem _ incp,mem_image_of_mem _ incq,?_⟩
    exact image_mono fun w hw=>(sub w hw).trans_le br
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_nonzero_singular_point_has_compact_connected_material_ideal_fiber
