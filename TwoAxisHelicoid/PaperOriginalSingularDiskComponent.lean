import TwoAxisHelicoid.TwoAxisSlabFoliationOfFlatPlane
import TwoAxisHelicoid.TwoAxisSingularConicalWedge

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- At a nonzero raw singularity, one genuine transverse disk of any
prescribed outer scale contains every original sample in a uniformly
smaller concentric ball. The shrink factor is independent of the singular
point, the surface, and the original dilation sequence. -/
theorem raw_singular_samples_in_one_original_disk :
    ∃ε:ℝ,0<ε ∧ ε≤1/4 ∧ ∀(s:PaperSurface) {a:ℕ→ℝ},(∀n,0<a n)→Tendsto a atTop (𝓝 0)→
      ∀z:E3,z≠0 →
      (∀V∈𝓝 z,∀K:ℝ,∀ᶠ n in atTop,∃p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V ∧
        K < surfaceCurvatureScale (fun t=>a n • s.position t) p) →
      ∀R:ℝ,0<R→R≤‖z‖/2→∀ᶠ n in atTop,∃t∈Ioo (R/2) R,∃p:s.carrier,
        let Y:=fun q=>a n • s.position q
        let X:=coordinateToEuclidean ∘ Y
        TransverseDiskCutAt Y z t ∧ X p∈ball z (ε*R) ∧
        ∀q:s.carrier,X q∈ball z (ε*R)→q∈connectedComponentIn (X ⁻¹' ball z t) p:=by
  obtain ⟨k,A,kp,ks,ap,est⟩:=paper_unconditional_two_near_sheets_estimate
  let ε:=k/(4*A)
  have Apos:0<A:=by linarith
  have ep:0<ε:=by dsimp [ε];positivity
  refine ⟨ε,ep,by dsimp [ε];rw [div_le_iff₀ (by positivity)];linarith,?_⟩
  intro s a pos shrinks z zn blowup R rp rd
  obtain ⟨B,bp,cut⟩:=paper_dilated_transverse_ball_disks s
  let r:=R/(4*A)
  have small:0<r:=by dsimp [r];positivity
  have ar:A*r=R/4:=by dsimp [r];field_simp [Apos.ne']
  have rsmall:r≤R/4:=by rw [←ar];nlinarith [mul_nonneg (sub_nonneg.mpr ap.le) small.le]
  have scale:ε*R=k*r:=by dsimp [ε,r];ring
  have bound:∀ᶠ n in atTop,a n*B<‖z‖/4:=by
    filter_upwards [shrinks.eventually (gt_mem_nhds (show 0<‖z‖/4/B from div_pos (div_pos (norm_pos_iff.mpr zn) (by norm_num)) bp))] with n hn
    exact (lt_div_iff₀ bp).mp hn
  filter_upwards [bound,blowup (ball z (k*r)) (ball_mem_nhds _ (mul_pos kp small)) r⁻¹] with n far h
  obtain ⟨p,pl,large⟩:=h
  let Y:=fun q=>a n • s.position q
  let X:=coordinateToEuclidean ∘ Y
  have xeq:X=fun q=>a n • coordinateToEuclidean (s.position q):=by funext q;exact map_smul _ _ _
  obtain ⟨t,ts,ct⟩:=cut (a n) (pos n) (R/8) (by positivity) z (by linarith)
  have cutT:TransverseDiskCutAt Y z t:=by unfold TransverseDiskCutAt;change (_ ∧ _);rw [show coordinateToEuclidean ∘ Y=X from rfl,xeq];exact ct
  refine ⟨t,⟨by linarith [ts.1],by linarith [ts.2]⟩,p,cutT,?_,?_⟩
  · change X p∈_
    rwa [xeq,scale]
  intro q ql
  by_contra miss
  let _ : T2Space s.carrier:=s.closedEmbedding.isEmbedding.t2Space
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ : PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  have emb:IsClosedEmbedding Y:=(Homeomorph.smulOfNeZero (a n) (pos n).ne').isClosedEmbedding.comp s.closedEmbedding
  have reg:∀w,RegularImmersionChart Y (chartAt ℂ w):=fun w=>by
    simpa only [sub_zero] using regular_chart_positive_dilation (s.regular_charts w) (pos n) 0
  have minimal:∀w,coordinateMeanCurvature (Y ∘ (chartAt ℂ w).symm) ((chartAt ℂ w) w)=0:=fun w=>by
    simpa only [Y,Function.comp_def,sub_zero] using coordinate_minimal_dilation_translation (pos n).ne' 0 (s.minimal w)
  have nearP:X p∈ball z (k*r):=xeq ▸ pl
  have nearQ:X q∈ball z (k*r):=scale ▸ ql
  have le:=est emb reg minimal small (show A*r<t by rw [ar];linarith [ts.1]) cutT nearP nearQ miss
    (fun w _=>PathConnectedSpace.joined q w) (fun d hd=>by
      have triangle:‖z‖≤‖d‖+dist d z:=by have u:=dist_triangle z d 0;simpa [dist_comm z d,add_comm] using u
      obtain ⟨v,vs,cv⟩:=cut (a n) (pos n) (r/2) (by positivity) d (by linarith [mem_ball.mp hd])
      refine ⟨v,⟨by linarith [vs.1],by linarith [vs.2]⟩,?_⟩
      unfold TransverseDiskCutAt;change (_ ∧ _);rw [show coordinateToEuclidean ∘ Y=X from rfl,xeq];exact cv)
  exact large.not_ge le
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_singular_samples_in_one_original_disk
