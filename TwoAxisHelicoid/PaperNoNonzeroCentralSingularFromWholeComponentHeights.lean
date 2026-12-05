import TwoAxisHelicoid.PaperOneSidedCurvatureAtActualTransverseDiskCuts
import TwoAxisHelicoid.PaperDilatedDiskCutWindow
import TwoAxisHelicoid.CurvatureScaleDilation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace Manifold ContDiff

/-- A nonzero point of the central plane is regular. A translate of the
plane supports the whole true transverse disk of any nearby material mark,
so the one-sided disk estimate bounds its curvature. -/
theorem component_positive_height_collapse_excludes_nonzero_central_blowup
    (s:PaperSurface)(a:ℕ→ℝ)(ap:∀i,0<a i)(sh:Tendsto a atTop (𝓝 0)){n:E3}(un:‖n‖=1):
    let X:=coordinateToEuclidean ∘ s.position
    (∀A ε:ℝ,0<ε→∀ᶠ i:ℕ in atTop,∀p q:s.carrier,let Y:=fun w=>a i • X w
      q∈connectedComponentIn (Y ⁻¹' ball 0 A) p→|max (inner ℝ (Y q) n) 0-max (inner ℝ (Y p) n) 0|<ε)→
    ∃κ>0,∀o:E3,o≠0→inner ℝ o n=0→∀ᶠ i:ℕ in atTop,∀p:s.carrier,dist (a i • X p) o<κ*‖o‖→
      surfaceCurvatureScale (fun w=>a i • s.position w) p≤(‖o‖/16)⁻¹:=by
  intro X collapse
  let cm:=paper_unconditional_one_sided_disk_estimate
  have ep:0<cm.choose:=cm.choose_spec.1
  let ζ:ℝ:=min 1 cm.choose
  have positive:0<ζ:=lt_min zero_lt_one ep
  refine ⟨ζ/512,by positivity,?_⟩
  intro o nz onPlane
  let r:=‖o‖/16
  have rp:0<r:=div_pos (norm_pos_iff.mpr nz) (by norm_num)
  let α:=ζ*r/8
  have hp:0<α:=by dsimp [α];positivity
  have hr:α≤r/8:=by dsimp [α];linarith only [mul_le_mul_of_nonneg_right (show ζ≤1 from min_le_left _ _) rp.le]
  have he:α≤cm.choose*r/8:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (show ζ≤cm.choose from min_le_right _ _) rp.le) (by norm_num)
  let c:=o+α • n
  have gap:dist c o=α:=by simp only [c,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hp.le,un,mul_one]
  have centerHeight:inner ℝ c n=α:=by rw [show c=o+α • n from rfl,inner_add_left,real_inner_smul_left,onPlane,real_inner_self_eq_norm_sq,un,one_pow,mul_one,zero_add]
  let A:=‖c‖+4*r
  obtain ⟨B,_,cuts⟩:=paper_dilated_transverse_disk_cuts_in_every_window s
  have small:Tendsto (fun i=>a i*B) atTop (𝓝 0):=by simpa only [zero_mul] using sh.mul_const B
  filter_upwards [small.eventually (gt_mem_nhds rp),collapse A (α/4) (by positivity)] with i far control p hp₀
  let Y:=fun q=>a i • s.position q
  let Z:=coordinateToEuclidean ∘ Y
  have coord:Z=fun w=>a i • X w:=funext (fun w=>map_smul _ _ _)
  have rad:ζ/512*‖o‖=α/4:=by dsimp [α,r];ring
  rw [rad] at hp₀
  have distP:dist (Z p) o<α/4:=coord ▸ hp₀
  have near:dist (Z p) c<α/4+α:=(dist_triangle (Z p) o c).trans_lt (by rw [dist_comm o,gap];linarith only [distP])
  have er:‖o‖=16*r:=by dsimp [r];ring
  have lower:=dist_triangle o c 0
  rw [dist_zero_right,dist_zero_right,dist_comm o,gap] at lower
  obtain ⟨t,ts,cut⟩:=cuts (a i) (ap i) c (2*r) (3*r) (by positivity) (by linarith) (by linarith only [far,lower,er,hr,rp])
  have actual:regularDiskCutAt Y c t:=by
    unfold regularDiskCutAt
    change (_ ∧ _)
    change _ at cut
    dsimp only at cut
    change (∀q:s.carrier,dist (Z q) c=t → _) ∧ _
    rw [coord];exact cut
  have nearR:dist (Z p) c<t/2:=by linarith only [near,hr,ts.1,rp]
  have nearE:dist (Z p) c<cm.choose*(t/2):=by nlinarith only [near,he,mul_lt_mul_of_pos_left ts.1 ep,ep,rp]
  have emb:IsClosedEmbedding Y:=(Homeomorph.smulOfNeZero (a i) (ap i).ne').isClosedEmbedding.comp s.closedEmbedding
  have reg:∀q,RegularImmersionChart Y (chartAt ℂ q):=fun q=>by
    simpa only [sub_zero] using regular_chart_positive_dilation (s.regular_charts q) (ap i) 0
  have minimal:∀q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0:=fun q=>by
    simpa only [Y,Function.comp_def,sub_zero] using coordinate_minimal_dilation_translation (ap i).ne' 0 (s.minimal q)
  let U:=connectedComponentIn (Z ⁻¹' ball c t) p
  have pu:p∈U:=mem_connectedComponentIn (show Z p∈ball c t from nearR.trans (half_lt_self (by linarith only [ts.1,rp])))
  have zc:Continuous Z:=coordinateToEuclidean.continuous.comp emb.continuous
  have closed:closure U⊆Z ⁻¹' closedBall c t:=closure_minimal
    ((connectedComponentIn_subset _ _).trans (preimage_mono ball_subset_closedBall)) (isClosed_closedBall.preimage zc)
  have same:closure U⊆connectedComponentIn (Z ⁻¹' ball 0 A) p:=by
    apply isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn (subset_closure pu)
    intro q hq
    have ltd:dist (Z q) c≤t:=closed hq
    have tri:=dist_triangle (Z q) c 0
    rw [dist_zero_right,dist_zero_right] at tri
    apply mem_ball_zero_iff.mpr
    dsimp [A];linarith only [tri,ltd,ts.2,rp]
  have ph:inner ℝ (Z p) n<α/4:=by
    have abs:=abs_real_inner_le_norm (Z p-o) n
    rw [inner_sub_left,onPlane,sub_zero,un,mul_one,←dist_eq_norm] at abs
    exact (le_abs_self _).trans_lt (abs.trans_lt distP)
  have side(q:s.carrier)(hq:q∈closure U):0 < inner ℝ (Z q-c) (-n):=by
    have inV:=same hq
    have hh:=control p q (coord ▸ inV)
    change |max (inner ℝ (Z q) n) 0-max (inner ℝ (Z p) n) 0|<α/4 at hh
    rw [inner_neg_right,inner_sub_left,centerHeight]
    have smallp:max (inner ℝ (Z p) n) 0<α/4:=max_lt ph (by positivity)
    linarith only [(abs_lt.mp hh).2,le_max_left (inner ℝ (Z q) n) 0,smallp,hp]
  have bd:=curvature_bound_of_single_transverse_disk_on_one_side cm emb reg minimal p c (-n)
    (by rw [norm_neg,un]) (by linarith only [rp,ts.1]) actual nearR nearE side
  have size:r≤t/2:=by linarith only [ts.1]
  exact bd.trans (inv_anti₀ rp size)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.component_positive_height_collapse_excludes_nonzero_central_blowup
