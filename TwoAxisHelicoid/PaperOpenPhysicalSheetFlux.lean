import TwoAxisHelicoid.PaperPhysicalGraphFluxIdentity
import TwoAxisHelicoid.PaperConnectedFluxOrientation

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

/-- On one connected unwrapped physical sheet the actual globally
defined, axis-normalizable height conjugate has the graph-conormal
formula with one common sign throughout the sheet. -/
theorem connected_realized_log_sheet_flux
    (m:E3)(unit:‖m‖=1)(Y Z:ℂ→E3)(F:ℂ→ℂ)(φ:E3→ℝ)(R b:ℝ)(rp:0<R)
    (emb:Topology.IsEmbedding (fun w:complexUnitDisk=>Z (w:ℂ)))
    (geo:∀w∈complexUnitDisk,HarmonicAt Z w ∧
      (inner ℝ (fderiv ℝ Z w 1) (fderiv ℝ Z w I)=0 ∧ ‖fderiv ℝ Z w 1‖=‖fderiv ℝ Z w I‖) ∧ Injective (fderiv ℝ Z w))
    (an:AnalyticOnNhd ℂ F complexUnitDisk)
    (rep:∀w∈complexUnitDisk,(F w).re=inner ℝ (Z w) m ∧ (F w).im=φ (Z w)+b)
    (cY:Continuous Y)(ins:∀w,Y w∈range (fun w:complexUnitDisk=>Z (w:ℂ)))
    (u:ℂ→ℝ)(U:Set ℂ)(op:IsOpen U)(conn:IsPreconnected U)
    (sm:∀z∈U,ContDiffAt ℝ ∞ Y z ∧ ContDiffAt ℝ ∞ u z)
    (graph:∀w∈U,Y w=((normalReferencePlaneCoordinates unit (Complex.exp w*(R:ℂ))):E3)+u w • m):
    ∃σ:ℝ,(σ=1 ∨ σ= -1) ∧ ∀z∈U,ContDiffAt ℝ ∞ (φ ∘ Y) z ∧
      let W:=Real.sqrt (1+((fderiv ℝ u z 1)^2+(fderiv ℝ u z I)^2)/‖Complex.exp z*(R:ℂ)‖^2)
      W * fderiv ℝ (φ ∘ Y) z 1= -σ*fderiv ℝ u z I ∧ W*fderiv ℝ (φ ∘ Y) z I=σ*fderiv ℝ u z 1:=by
  obtain ⟨G,cG,maps,smooth⟩:=embedded_regular_disk_smooth_physical_lift Z Y emb
    (fun w hw=>⟨(geo _ hw).1,(geo _ hw).2.2⟩) cY ins
  let J(z:ℂ):=‖fderiv ℝ Z (G z) 1‖^2*((fderiv ℝ G z 1).re*(fderiv ℝ G z I).im-
    (fderiv ℝ G z 1).im*(fderiv ℝ G z I).re)
  let S(z:ℂ):=‖Complex.exp z*(R:ℂ)‖^2
  let W(z:ℂ):=Real.sqrt (1+((fderiv ℝ u z 1)^2+(fderiv ℝ u z I)^2)/S z)
  have cj:ContinuousOn J U:=by
    intro z hz
    have xs:ContDiffAt ℝ ∞ (surfaceCartesianEquiv ∘ Z) (G z):=by
      apply contDiffAt_pi.mpr
      intro i
      exact (_root_.HarmonicAt.analyticAt (((geo _ (maps z).1).1.comp_CLM surfaceCartesianEquiv.toContinuousLinearMap).comp_CLM (ContinuousLinearMap.proj i))).contDiffAt
    have sZ:ContDiffAt ℝ ∞ Z (G z):=by
      convert coordinateToEuclidean.contDiff.contDiffAt.comp (G z) xs using 1
      exact (funext (fun w=>surfaceEuclidean_toCartesian (Z w))).symm
    have a:ContinuousAt (fun w=>fderiv ℝ Z (G w) 1) z:=((sZ.continuousAt_fderiv (by simp)).comp cG.continuousAt).clm_apply continuousAt_const
    have d(v:ℂ):ContinuousAt (fun w=>fderiv ℝ G w v) z:=
      ((smooth z (sm z hz).1).continuousAt_fderiv (by simp)).clm_apply continuousAt_const
    exact ((a.norm.pow 2).mul (((Complex.continuous_re.continuousAt.comp (d 1)).mul (Complex.continuous_im.continuousAt.comp (d I))).sub
      ((Complex.continuous_im.continuousAt.comp (d 1)).mul (Complex.continuous_re.continuousAt.comp (d I))))).continuousWithinAt
  have pos(z:ℂ)(_hz:z∈U):0<S z:=sq_pos_of_pos (norm_pos_iff.mpr (mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr rp.ne')))
  have laws(z:ℂ)(hz:z∈U):J z≠0 ∧ |J z|=S z*W z ∧
      J z*fderiv ℝ (φ ∘ Y) z 1= -S z*fderiv ℝ u z I ∧ J z*fderiv ℝ (φ ∘ Y) z I=S z*fderiv ℝ u z 1:=
    realized_log_minimal_graph_flux_identity m unit Y Z G F φ R b rp u
      (fun w hw=>⟨(geo _ hw).1,(geo _ hw).2.1⟩) an rep maps ((smooth _ (sm z hz).1).differentiableAt (by simp))
      ((sm z hz).2.differentiableAt (by simp)) (Filter.mem_of_superset (op.mem_nhds hz) (fun w hw=>graph w hw))
  obtain ⟨σ,sgn,flux⟩:=common_log_graph_flux_orientation conn J S W _ _ _ _ cj pos laws
  have actual:φ ∘ Y=fun w=>(Complex.imCLM ∘ F ∘ G) w-b:=by
    funext w;change φ (Y w)=(F (G w)).im-b;rw [(rep _ (maps w).1).2,(maps w).2];ring
  refine ⟨σ,sgn,fun z hz=>⟨?_,flux z hz⟩⟩
  rw [actual]
  have imSm:ContDiffAt ℝ ∞ (Complex.imCLM ∘ F) (G z):=
    (_root_.HarmonicAt.analyticAt ((an _ (maps _).1).harmonicAt.comp_CLM Complex.imCLM)).contDiffAt
  exact (imSm.comp z (smooth z (sm z hz).1)).sub contDiffAt_const
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.connected_realized_log_sheet_flux
