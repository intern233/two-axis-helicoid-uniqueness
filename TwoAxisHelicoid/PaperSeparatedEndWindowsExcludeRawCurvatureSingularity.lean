import TwoAxisHelicoid.PaperRoundEndLineSeparatesAngularWindows
import TwoAxisHelicoid.PaperOriginalSingularDiskComponent
import TwoAxisHelicoid.PaperMarkedNormalizedAreaConcentration
import TwoAxisHelicoid.PaperBlowdownUniformCollarLocalization
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric MeasureTheory Function
open scoped Topology Manifold ContDiff ENNReal

theorem marked_concentration_has_material_sample_in_every_ball
    (s:PaperSurface){D:Set s.carrier}{a:ℕ→ℝ}{l:Filter ℕ}{z:E3}
    (mass:z∈areaConcentrationSet (s.rescaledAreaFrom D a) l){R:ℝ}(rp:0<R):
    ∀ᶠ i in l,∃p∈D,a i • coordinateToEuclidean (s.position p)∈ball z R:=by
  have lim:=mass (ball z R) (ball_mem_nhds z rp)
  filter_upwards [lim.eventually_const_lt (show (0:ℝ≥0∞)<⊤ from by simp)] with i hi
  by_contra! miss
  have empty:D∩(fun p=>a i • coordinateToEuclidean (s.position p)) ⁻¹' ball z R=∅:=by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro p h;exact miss p h.1 h.2
  simp only [PaperSurface.rescaledAreaFrom,empty,measure_empty,mul_zero,lt_self_iff_false] at hi

/-- A nonzero point carrying all ideal angular concentrations cannot be
a raw curvature singularity away from a separating material line. At a
singularity all nearby physical samples belong to one original transverse
disk; that disk would meet both separated ideal windows while missing the line. -/
theorem two_separated_ideal_windows_rule_out_original_curvature_blowup
    (s:PaperSurface){M:Set E3}(j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph M ℂ){r R:ℝ}(core:IsCompact d.sourceᶜ)
    (target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})(lim:Tendsto (fun p:M=>‖d p‖) (cocompact M) (𝓝 r))
    {Λ:Set M}(separate:RoundEndLineSeparatesAngularWindows d r Λ)
    {line:Set E3}(closed:IsClosed line)(lineScale:∀p∈Λ,∀c:ℝ,0<c→c • (p:E3)∈line)
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(pos:∀n,0<a n)(shr:Tendsto a atTop (𝓝 0))
    {z:E3}(zn:z≠0)(off:z∉line)
    (mass:∀u:RoundEndIdealCircle r,∀V∈𝓝 (u:ℂ),z∈areaConcentrationSet
      (s.rescaledAreaFrom {q|j q∈d.source ∧ d (j q)∈V} a) (l:Filter ℕ)):
    ¬∀V∈𝓝 z,∀B:ℝ,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V ∧
      B<surfaceCurvatureScale (fun p=>a i • s.position p) q:=by
  intro blow
  obtain ⟨u,v,U,nu,V,nv,t,rt,split⟩:=separate
  obtain ⟨δ,dp,away⟩:=Metric.isOpen_iff.mp closed.isOpen_compl z off
  let H:=min δ (‖z‖/2)
  have hp:0<H:=lt_min dp (half_pos (norm_pos_iff.mpr zn))
  obtain ⟨k,kp,_,disk⟩:=raw_singular_samples_in_one_original_disk
  have small:=blowdown_points_away_from_origin_in_collar d core target lim pos (shr.mono_left finer)
    (half_pos (norm_pos_iff.mpr zn)) (sub_pos.mpr rt)
  have cm:=disk s pos shr z zn blow H hp (min_le_right _ _)
  have pu:=marked_concentration_has_material_sample_in_every_ball s (mass u U nu) (mul_pos kp hp)
  have pv:=marked_concentration_has_material_sample_in_every_ball s (mass v V nv) (mul_pos kp hp)
  obtain ⟨i,cm,small,⟨x,xx,xs⟩,⟨y,yy,ys⟩⟩:=((Filter.Eventually.and (finer cm) (small.and (pu.and pv)))).exists
  obtain ⟨ρ,bnds,p,_,_,contain⟩:=cm
  let Z:=fun q:s.carrier=>a i • coordinateToEuclidean (s.position q)
  have eq:coordinateToEuclidean ∘ (fun q=>a i • s.position q)=Z:=by funext q;exact map_smul _ _ _
  rw [eq] at contain
  let K:=connectedComponentIn (Z ⁻¹' ball z ρ) p
  let W:=j '' K
  have physical(q:s.carrier)(hq:q∈K):Z q∈ball z H:=ball_subset_ball bnds.2.le (connectedComponentIn_subset (Z ⁻¹' ball z ρ) p hq)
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
  · exact ⟨j x,⟨x,contain x xs,rfl⟩,xx.2⟩
  · exact ⟨j y,⟨y,contain y ys,rfl⟩,yy.2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.marked_concentration_has_material_sample_in_every_ball
#print axioms TwoAxisHelicoid.Paper.two_separated_ideal_windows_rule_out_original_curvature_blowup
