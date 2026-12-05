import TwoAxisHelicoid.PaperPrescribedReflectedEndpointsAreSeparated
import TwoAxisHelicoid.PaperEscapingMaterialLimitFiber
import TwoAxisHelicoid.PaperRoundEndLineSeparatesAngularWindows
import TwoAxisHelicoid.PaperOriginalSingularDiskComponent
import TwoAxisHelicoid.PaperMarkedNormalizedAreaConcentration
import TwoAxisHelicoid.PaperBlowdownUniformCollarLocalization
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric MeasureTheory Function
open scoped Topology Manifold ContDiff ENNReal

/-- At a real curvature singularity disjoint from the separating line, the
material fiber cannot simultaneously contain labels from opposite windows. -/
theorem genuine_singular_fiber_cannot_contain_both_signed_material_labels
    (s:PaperSurface){M:Set E3}(j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph M ℂ){r R:ℝ}(core:IsCompact d.sourceᶜ)
    (target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})(lim:Tendsto (fun p:M=>‖d p‖) (cocompact M) (𝓝 r))
    {Λ:Set M}{u v:RoundEndIdealCircle r}(separate:RoundEndSpecifiedWindows d r Λ u v)
    {line:Set E3}(closed:IsClosed line)(lineScale:∀p∈Λ,∀c:ℝ,0<c→c • (p:E3)∈line)
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(pos:∀n,0<a n)(shr:Tendsto a atTop (𝓝 0))
    {z:E3}(zn:z≠0)(off:z∉line)
    (blow:∀V∈𝓝 z,∀B:ℝ,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V ∧
      B<surfaceCurvatureScale (fun p=>a i • s.position p) q):
    let F:=materialLimitFiber l (fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)) (d ∘ j) z
    (u:ℂ)∈F → (v:ℂ)∉F:=by
  intro F hu hv
  obtain ⟨U,nu,V,nv,t,rt,split⟩:=separate
  obtain ⟨δ,dp,away⟩:=Metric.isOpen_iff.mp closed.isOpen_compl z off
  let H:=min δ (‖z‖/2)
  have hp:0<H:=lt_min dp (half_pos (norm_pos_iff.mpr zn))
  obtain ⟨k,kp,_,disk⟩:=raw_singular_samples_in_one_original_disk
  have small:=blowdown_points_away_from_origin_in_collar d core target lim pos (shr.mono_left finer)
    (half_pos (norm_pos_iff.mpr zn)) (sub_pos.mpr rt)
  have cm:=disk s pos shr z zn blow H hp (min_le_right _ _)
  obtain ⟨p,pz,up⟩:=hu
  obtain ⟨q,qz,vq⟩:=hv
  have b:=ball_mem_nhds z (mul_pos kp hp)
  obtain ⟨i,cm,small,xs,xx,ys,yy⟩:=((Filter.Eventually.and (finer cm) (small.and
    ((pz.eventually b).and ((up.eventually nu).and ((qz.eventually b).and (vq.eventually nv))))))).exists
  obtain ⟨ρ,bnds,seed,_,_,contain⟩:=cm
  let Z:=fun q:s.carrier=>a i • coordinateToEuclidean (s.position q)
  have eq:coordinateToEuclidean ∘ (fun q=>a i • s.position q)=Z:=by funext q;exact map_smul _ _ _
  rw [eq] at contain
  let K:=connectedComponentIn (Z ⁻¹' ball z ρ) seed
  let W:=j '' K
  have physical(q:s.carrier)(hq:q∈K):Z q∈ball z H:=ball_subset_ball bnds.2.le (connectedComponentIn_subset (Z ⁻¹' ball z ρ) seed hq)
  have inEnd(q:s.carrier)(hq:q∈K):j q∈d.source ∧ ‖d (j q)‖<t:=by
    have near:=physical q hq
    have b:dist z (Z q)<H:=by simpa only [mem_ball,dist_comm] using near
    have tr:=dist_triangle z (Z q) 0
    simp only [dist_zero_right] at tr
    have far:‖z‖/2≤‖a i • (j q:E3)‖:=by
      rw [jp];change ‖z‖/2≤‖Z q‖;linarith [min_le_right δ (‖z‖/2)]
    obtain ⟨src,_,bnd⟩:=small (j q) far
    exact ⟨src,by linarith⟩
  apply split W (isPreconnected_connectedComponentIn.image _ j.continuous.continuousOn)
    (by rintro _ ⟨q,hq,rfl⟩;exact (inEnd q hq).1) (by rintro _ ⟨q,hq,rfl⟩;exact (inEnd q hq).2)
  · apply Set.disjoint_left.mpr
    rintro _ ⟨q,hq,rfl⟩ hline
    have bad:=lineScale (j q) hline (a i) (pos i)
    rw [jp] at bad
    exact away (ball_subset_ball (min_le_left _ _) (physical q hq)) bad
  · exact ⟨j (p i),⟨p i,contain (p i) xs,rfl⟩,xx⟩
  · exact ⟨j (q i),⟨q i,contain (q i) ys,rfl⟩,yy⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.genuine_singular_fiber_cannot_contain_both_signed_material_labels
