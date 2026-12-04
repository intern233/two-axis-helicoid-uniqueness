import TwoAxisHelicoid.PaperConformalPointwiseFluxChord
import TwoAxisHelicoid.PaperIntervalLocalFluxBound

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace NNReal

/-- Every ambient Lipschitz path on the actual disk bounds the
increment of the physical height-flux potential by four times its
Lipschitz constant, even when the path is only obtained as a limit. -/
theorem embedded_disk_flux_along_lipschitz_physical_path
    (Z:ℂ→E3)(F:ℂ→ℂ)(φ:E3→ℝ)(m:E3)(b:ℝ)(unit:‖m‖=1)
    (emb:Topology.IsEmbedding (fun w:complexUnitDisk=>Z (w:ℂ)))
    (geo:∀w∈complexUnitDisk,HarmonicAt Z w ∧
      (inner ℝ (fderiv ℝ Z w 1) (fderiv ℝ Z w I)=0 ∧ ‖fderiv ℝ Z w 1‖=‖fderiv ℝ Z w I‖) ∧ Injective (fderiv ℝ Z w))
    (an:AnalyticOnNhd ℂ F complexUnitDisk)
    (rep:∀w∈complexUnitDisk,(F w).re=inner ℝ (Z w) m ∧ (F w).im=φ (Z w)+b)
    (γ:unitInterval→E3){K:ℝ≥0}(lp:LipschitzWith K γ)(im:∀t,γ t∈range (fun w:complexUnitDisk=>Z (w:ℂ))):
    |φ (γ 1)-φ (γ 0)|≤4*(K:ℝ):=by
  classical
  let X:complexUnitDisk→E3:=fun w=>Z (w:ℂ)
  let _ : Nonempty complexUnitDisk:=⟨⟨0,by simp [complexUnitDisk]⟩⟩
  let g(t:unitInterval):=invFun X (γ t)
  have eq(t:unitInterval):X (g t)=γ t:=invFun_eq (im t)
  have cg:Continuous g:=emb.continuous_iff.mpr (show Continuous (X ∘ g) from (funext eq:X ∘ g=γ) ▸ lp.continuous)
  let G(t:unitInterval):ℂ:=(g t:ℂ)
  have cG:Continuous G:=continuous_subtype_val.comp cg
  have inside(t):G t∈complexUnitDisk:=(g t).property
  let f(t:unitInterval):=(F (G t)).im
  have cf:Continuous f:=Complex.continuous_im.comp
    ((continuousOn_iff_continuous_domRestrict.mp an.continuousOn).comp cg)
  have loc(t:unitInterval):∀ᶠ s in 𝓝 t,|f s-f t|≤(4*(K:ℝ))*dist s t:=by
    have near:=regular_disk_height_conjugate_local_chord Z F m unit geo an (fun w hw=>(rep _ hw).1) (inside t)
    filter_upwards [cG.continuousAt.tendsto.eventually near] with s close
    change |f s-f t|≤4*dist (X (g s)) (X (g t)) at close
    rw [eq,eq] at close
    exact close.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (lp.dist_le_mul s t) (show (0:ℝ)≤4 by norm_num))
  have bd:=unit_interval_flux_bound_of_local_chords f cf _ loc
  have e(t:unitInterval):f t=φ (γ t)+b:=by
    change (F (G t)).im=_
    rw [(rep _ (inside t)).2]
    exact congrArg (fun z=>φ z+b) (eq t)
  simpa only [e,add_sub_add_right_eq_sub] using bd
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.embedded_disk_flux_along_lipschitz_physical_path
