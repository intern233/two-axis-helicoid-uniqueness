import TwoAxisHelicoid.PaperWholeIdealFiberAtActualSingularPoint
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology

/-- On each sufficiently late original disk near a nonzero curvature singularity,
every value in any compact interval strictly between two limiting label values is
realized simultaneously. The observable may be defined on just an open set
containing this one material fiber. -/
theorem actual_singular_disks_uniformly_realize_intermediate_material_values
    (s:PaperSurface){M:Set E3}(j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph M ℂ)(core:IsCompact d.sourceᶜ)
    {r:ℝ}(rad:Tendsto (fun p:M=>‖d p‖) (cocompact M) (𝓝 r))
    (a:ℕ→ℝ)(ap:∀i,0<a i)(shr:Tendsto a atTop (𝓝 0))
    (l:Ultrafilter ℕ)(fine:(l:Filter ℕ)≤atTop){z:E3}(nz:z≠0)
    (sing:∀U∈𝓝 z,∀C:ℝ,∀ᶠ i in atTop,∃q:s.carrier,
      a i • coordinateToEuclidean (s.position q)∈U ∧ C<surfaceCurvatureScale (fun w=>a i • s.position w) q)
    (O:Set ℂ)(op:IsOpen O)(h:ℂ→ℝ)(hc:ContinuousOn h O)
    (u v:ℂ)(lo hi:ℝ)(low:h u<lo)(high:hi<h v)(b:ℝ)(bp:0<b):
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let F:=materialLimitFiber l X (d ∘ j) z
    F⊆O → u∈F → v∈F → ∀ᶠ i in (l:Filter ℕ),∀t∈Icc lo hi,∃q:s.carrier,
      X i q∈ball z b ∧ j q∈d.source ∧ d (j q)∈O ∧ h (d (j q))=t:=by
  intro X F cover fu fv
  let :Nonempty s.carrier:=⟨(Classical.choose fu) 0⟩
  have compactLabels(q:ℕ→s.carrier)(cv:Tendsto (fun i=>X i (q i)) (l:Filter ℕ) (𝓝 z)):
      ∃w:ℂ,Tendsto (fun i=>d (j (q i))) (l:Filter ℕ) (𝓝 w):=by
    have pos:Tendsto (fun i=>a i • (j (q i):E3)) (l:Filter ℕ) (𝓝 z):=by simpa only [jp] using cv
    have far:=nonzero_spatial_blowdown_samples_tendsto_cocompact ap (shr.mono_left fine) nz pos
    obtain ⟨mark,lim⟩:=escaping_material_ultrafilter_has_round_ideal_label d rad l (j ∘ q) far
    exact ⟨mark,lim⟩
  obtain ⟨ρ,rp,good⟩:=material_limit_fiber_eventually_in_open l fine X (d ∘ j) z compactLabels op cover
  let B:=min (min b ρ) (‖z‖/2)
  have zn:0<‖z‖:=norm_pos_iff.mpr nz
  have Bp:0<B:=lt_min (lt_min bp rp) (half_pos zn)
  have Bb:B≤b:= (min_le_left ..).trans (min_le_left ..)
  have Br:B≤ρ:= (min_le_left ..).trans (min_le_right ..)
  have Bz:B≤‖z‖/2:= min_le_right .. 
  obtain ⟨ε,ep,_,cut⟩:=raw_singular_samples_in_one_original_disk
  have source:IsCompact (j ⁻¹' d.sourceᶜ):=j.isProperMap.isCompact_preimage core
  have off:(0:E3)∉closedBall z B:=by
    intro bad
    have e:‖z‖≤B:=by simpa only [mem_closedBall,dist_zero_left] using bad
    linarith
  have away:=raw_compact_region_away_origin_avoids_original_core (s:=s) shr (isCompact_closedBall z B) off source
  have incu:=cover fu
  have incv:=cover fv
  obtain ⟨p,px,pu⟩:=fu
  obtain ⟨q,qx,qv⟩:=fv
  have hu:=((hc u incu).continuousAt (op.mem_nhds incu)).tendsto.comp pu
  have hv:=((hc v incv).continuousAt (op.mem_nhds incv)).tendsto.comp qv
  filter_upwards [fine (cut s ap shr z nz sing B Bp Bz),fine away,good,
    px (ball_mem_nhds _ (mul_pos ep Bp)),qx (ball_mem_nhds _ (mul_pos ep Bp)),
    hu.eventually_lt_const low,hv.eventually_const_lt high] with i layer clean marks pi qi pl qh
  obtain ⟨k,room,seed,_,_,disk⟩:=layer
  have eq:coordinateToEuclidean ∘ (fun w=>a i • s.position w)=X i:=funext fun w=>map_smul _ _ _
  rw [eq] at disk
  let K:=connectedComponentIn ((X i) ⁻¹' ball z k) seed
  have bound(w:s.carrier)(hw:w∈K):X i w∈ball z B:=
    ball_subset_ball room.2.le (connectedComponentIn_subset ((X i) ⁻¹' ball z k) seed hw)
  have inside(w:s.carrier)(hw:w∈K):j w∈d.source:= Classical.byContradiction (clean w (ball_subset_closedBall (bound w hw)))
  have goodO(w:s.carrier)(hw:w∈K):d (j w)∈O:=marks _ ((bound w hw).trans_le Br)
  have cont:ContinuousOn (h ∘ (d ∘ j)) K:=hc.comp (d.continuousOn.comp j.continuous.continuousOn inside) goodO
  have pK:p i∈K:=disk _ pi
  have qK:q i∈K:=disk _ qi
  intro t ht
  have tt:t∈Icc ((h ∘ (d ∘ j)) (p i)) ((h ∘ (d ∘ j)) (q i)):=⟨pl.le.trans ht.1,ht.2.trans qh.le⟩
  obtain ⟨w,hw,eq⟩:=(isPreconnected_connectedComponentIn.image _ cont).ordConnected.out
    (mem_image_of_mem (h ∘ (d ∘ j)) pK) (mem_image_of_mem _ qK) tt
  exact ⟨w,(bound w hw).trans_le Bb,inside w hw,goodO w hw,eq⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_singular_disks_uniformly_realize_intermediate_material_values
