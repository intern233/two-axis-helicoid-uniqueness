import TwoAxisHelicoid.PaperSpinPlanarSmoothMorseChart
import TwoAxisHelicoid.PaperSpinDistinctCriticalHeights
import TwoAxisHelicoid.CenteredGraphContactHessian
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology InnerProductSpace
open scoped ContDiff Manifold Gradient Topology SmoothPlanarSpin RealInnerProductSpace
local notation "Rplane" => 𝓘(ℝ,ℂ)
local notation "Rsq" => 𝓘(ℝ,ℝ × ℝ)
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- Physical Morse coordinates in the surface atlas, with both directions
smooth on actual open neighborhoods of the critical point. -/
theorem spin_surface_smooth_morse_chart {f:Y→ℝ} (sf : ContMDiff Rplane 𝓘(ℝ) ∞ f) {y:Y}
    (morse : spinSurfaceMorseAt f y) (critical : ¬spinSurfaceRegularAt f y) :
    ∃ (s t : ℝ) (q : OpenPartialHomeomorph Y (ℝ × ℝ)),s*s=1 ∧ t*t=1 ∧ y∈q.source ∧ q y=0 ∧
      (∀ᶠ w in 𝓝 y,ContMDiffAt Rplane Rsq ∞ q w) ∧
      (∀ᶠ z in 𝓝 (0:ℝ × ℝ),ContMDiffAt Rsq Rplane ∞ q.symm z) ∧
      ∀ᶠ w in 𝓝 y,f w=f y+s*(q w).1^2+t*(q w).2^2 := by
  obtain ⟨a,ys,m⟩ := morse
  let c:=chartAt ℂ a
  let u:=f ∘ c.symm
  let x:=c y
  have cr : fderiv ℝ u x=0 := not_not.mp (fun bad=>critical ⟨a,ys,bad⟩)
  have grad : gradient u x=0 := by unfold gradient;rw [cr,map_zero]
  have det := m grad
  have sm : ∀ᶠ z in 𝓝 x,ContDiffAt ℝ ∞ u z := by
    filter_upwards [c.open_target.mem_nhds (c.map_source ys)] with w hw
    exact (sf.contMDiffAt.comp w (smoothSurfaceChartInverse_at a hw)).contDiffAt
  let E := Complex.equivRealProdCLM.symm
  let G := fun p : ℝ × ℝ=>u (x+E p)
  obtain ⟨_,dg,hg⟩ := centered_graph_contact_hessian (sm.self_of_nhds.of_le (by simp)) grad det
  simp only [inner_zero_left,sub_zero] at dg hg
  have shift : ContDiff ℝ ∞ (fun p : ℝ × ℝ=>x+E p) := contDiff_const.add E.contDiff
  have toX : Tendsto (fun p : ℝ × ℝ=>x+E p) (𝓝 0) (𝓝 x) := by
    simpa only [map_zero,add_zero] using (shift.continuous.continuousAt (x:=0)).tendsto
  have smG : ∀ᶠ w in 𝓝 (0:ℝ × ℝ),ContDiffAt ℝ ∞ G w :=
    (toX.eventually sm).mono (fun w hw=>ContDiffAt.comp (g:=u) (f:=fun p : ℝ × ℝ=>x+E p) w hw shift.contDiffAt)
  obtain ⟨s,t,J,e,ss,tt,at0,e0,de,deback,model⟩ := spin_planar_smooth_morse_coordinates smG dg hg
  let T := (J.toHomeomorph.trans E.toHomeomorph).trans (Homeomorph.addRight x)
  let k := c.trans T.symm.toOpenPartialHomeomorph
  let q := k.trans e
  have T0 : T 0=x := by simp [T]
  have kz : k y=0 := T.injective (by change T (T.symm x)=T 0;rw [T.apply_symm_apply,T0])
  have ks : y∈k.source := ⟨ys,mem_univ _⟩
  have qs : y∈q.source := ⟨ks,show k y∈e.source by rw [kz];exact at0⟩
  have qy : q y=0 := by change e (k y)=0;rw [kz,e0]
  have coord (w:Y) : x+E (J (k w))=c w := by rw [add_comm];exact T.apply_symm_apply (c w)
  have lift : Tendsto k (𝓝 y) (𝓝 0) := kz ▸ k.continuousAt ks
  have G0 : G 0=f y := by change f (c.symm (x+E 0))=f y;rw [map_zero,add_zero,c.left_inv ys]
  have dT : ContDiff ℝ ∞ T := (E.contDiff.comp J.contDiff).add contDiff_const
  have dinv : ContDiff ℝ ∞ T.symm := J.symm.contDiff.comp (E.symm.contDiff.comp (contDiff_id.add contDiff_const))
  have inv0 : e.symm 0=0 := (congrArg e.symm e0.symm).trans (e.left_inv at0)
  have eTarget : (0:ℝ × ℝ)∈e.target := e0 ▸ e.map_source at0
  have back : Tendsto (T ∘ e.symm) (𝓝 0) (𝓝 x) := by
    have tend := dT.continuous.continuousAt.comp (e.symm.continuousAt eTarget)
    simpa only [Function.comp_apply,inv0,T0] using tend.tendsto
  refine ⟨s,t,q,ss,tt,qs,qy,?_,?_,?_⟩
  · filter_upwards [lift.eventually de,c.open_source.mem_nhds ys] with w dw cs
    have dk : ContMDiffAt Rplane Rsq ∞ k w := dinv.contMDiff.contMDiffAt.comp w (smoothSurfaceChart_at a cs)
    exact dw.contMDiffAt.comp w dk
  · filter_upwards [deback,back.eventually (c.open_target.mem_nhds (c.map_source ys))] with w dw cs
    exact (smoothSurfaceChartInverse_at a cs).comp w (dT.contMDiff.contMDiffAt.comp w dw.contMDiffAt)
  · filter_upwards [lift.eventually model,c.open_source.mem_nhds ys] with w eq ws
    change G (J (k w))=G 0+s*(q w).1^2+t*(q w).2^2 at eq
    rw [←G0,←eq]
    change f w=f (c.symm (x+E (J (k w))))
    rw [coord,c.left_inv ws]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_surface_smooth_morse_chart
