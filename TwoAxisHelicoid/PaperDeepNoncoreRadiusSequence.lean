import TwoAxisHelicoid.PaperGenuineMinimaOfEscapingDiskComponents
import TwoAxisHelicoid.PaperFiniteRadialTiltConformalEnd
import TwoAxisHelicoid.RegularChartNormalStability
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Manifold
open scoped Topology RealInnerProductSpace
/-- Unless one fixed inner fraction of every large physical ball lies in
its core component, there are genuine nearest noncore marks at escaping
physical radii that are negligible compared with their containing balls. -/
theorem original_core_connectivity_or_deep_radial_minima (s:PaperSurface) (core:s.carrier):
    let X:=coordinateToEuclidean ∘ s.position
    (∃ε>0,∃B>0,∀R:ℝ,B≤R→∀q:s.carrier,‖X q‖<ε*R→q∈connectedComponentIn (X ⁻¹' ball 0 R) core) ∨
    (∃(R:ℕ→ℝ)(p:ℕ→s.carrier),(∀i,0<R i) ∧ Tendsto R atTop atTop ∧
      (∀i,p i∉connectedComponentIn (X ⁻¹' ball 0 (R i)) core) ∧
      Tendsto (fun i=>‖X (p i)‖) atTop atTop ∧ Tendsto (fun i=>‖X (p i)‖/R i) atTop (𝓝 0) ∧
      (∀i q,q∈connectedComponentIn (X ⁻¹' ball 0 (R i)) (p i)→‖X (p i)‖≤‖X q‖) ∧
      ∀i (v:ℂ),inner ℝ (X (p i)) (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ (p i)).symm) ((chartAt ℂ (p i)) (p i)) v))=0):=by
  intro X
  by_cases connected:∃ε>0,∃B>0,∀R:ℝ,B≤R→∀q:s.carrier,‖X q‖<ε*R→q∈connectedComponentIn (X ⁻¹' ball 0 R) core
  · exact Or.inl connected
  right
  push Not at connected
  have choose(i:ℕ):∃R:ℝ,(i:ℝ)+1≤R ∧ ∃p:s.carrier,p∉connectedComponentIn (X ⁻¹' ball 0 R) core ∧
      p∈X ⁻¹' ball 0 R ∧ ‖X p‖/R≤1/((i:ℝ)+1) ∧
      (∀q∈connectedComponentIn (X ⁻¹' ball 0 R) p,‖X p‖≤‖X q‖) ∧
      ∀v:ℂ,inner ℝ (X p) (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p) v))=0:=by
    have d:0<(i:ℝ)+1:=by positivity
    obtain ⟨R,large,q,small,miss⟩:=connected (1/((i:ℝ)+1)) (by positivity) ((i:ℝ)+1) d
    have rp:=d.trans_le large
    have coef:1/((i:ℝ)+1)≤1:=(div_le_one d).mpr (by linarith only [Nat.cast_nonneg (α:=ℝ) i])
    have pin: X q∈ball 0 R:=by rw [mem_ball,dist_zero_right];exact small.trans_le ((mul_le_mul_of_nonneg_right coef rp.le).trans_eq (one_mul _))
    obtain ⟨p,pv,minimum,_,orth⟩:=original_ball_component_has_radius_minimum s q pin
    have eq:connectedComponentIn (X ⁻¹' ball 0 R) q=connectedComponentIn (X ⁻¹' ball 0 R) p:=connectedComponentIn_eq pv
    have notcore:p∉connectedComponentIn (X ⁻¹' ball 0 R) core:=by
      intro pc
      exact miss (by rw [(connectedComponentIn_eq pc).trans eq.symm];exact mem_connectedComponentIn pin)
    have b:‖X p‖≤‖X q‖:=minimum q (mem_connectedComponentIn pin)
    exact ⟨R,large,p,notcore,connectedComponentIn_subset _ _ pv,(div_le_iff₀ rp).mpr (b.trans small.le),
      (fun t ht=>minimum t (show t∈connectedComponentIn (X ⁻¹' ball 0 R) q from eq.symm ▸ ht)),orth⟩
  choose R big p miss pin ratio min ort using choose
  have rp(i:ℕ):0<R i:=(by positivity : 0<(i:ℝ)+1).trans_le (big i)
  have grow:Tendsto (fun i:ℕ=>(i:ℝ)+1) atTop atTop:=tendsto_atTop_mono (f:=fun i:ℕ=>(i:ℝ)) (fun i=>by linarith) tendsto_natCast_atTop_atTop
  have rt:Tendsto R atTop atTop:=tendsto_atTop_mono big grow
  have pt:Tendsto (fun i=>‖X (p i)‖) atTop atTop:=by
    apply Filter.tendsto_atTop.mpr
    intro b
    obtain ⟨B,_,away⟩:=original_noncore_ball_components_escape_spatially s core b
    filter_upwards [rt.eventually_ge_atTop B] with i hi
    exact (away (R i) hi (p i) (pin i) (miss i) _ (subset_closure (mem_connectedComponentIn (pin i)))).le
  have st:Tendsto (fun i=>‖X (p i)‖/R i) atTop (𝓝 0):=squeeze_zero (fun i=>div_nonneg (norm_nonneg _) (rp i).le) ratio
    (by simp only [one_div]; exact grow.inv_tendsto_atTop)
  exact ⟨R,p,rp,rt,miss,pt,st,min,ort⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_core_connectivity_or_deep_radial_minima

