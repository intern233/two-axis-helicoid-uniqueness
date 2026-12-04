import TwoAxisHelicoid.PaperSpinMarkedCoordinateDerivative
import Mathlib.Topology.Connected.Clopen
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Complex Topology Manifold
open scoped Topology ContDiff Manifold SmoothPlanarSpin
local notation "Rp" => 𝓘(ℝ,ℂ)
local notation "Cp" => 𝓘(ℂ,ℂ)
variable {Y Z:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold Cp ω Y]
    [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold Cp ω Z]

theorem spinMark_local_det_factor (f:Y→Z) (p y:Y)
    (dy:y∈(chartAt ℂ p).source) (dz:f y∈(chartAt ℂ (f p)).source) :
    ∃ c:ℝ,0<c ∧ LinearMap.det (spinMarkLocalDerivative f p y).toLinearMap=
      c*LinearMap.det (spinMarkDerivative f y).toLinearMap := by
  let u:=spinMarkCoframe (f p) (f y)
  let v:=spinMarkFrame p y
  have nu:u≠0:=by intro h;have inv:=spinMark_frame_inverse dz;change u*_=1 at inv;simp [h] at inv
  have nv:v≠0:=by intro h;have inv:=spinMark_frame_inverse dy;change _*v=1 at inv;simp [h] at inv
  refine ⟨‖u‖^2*‖v‖^2,mul_pos (sq_pos_of_pos (norm_pos_iff.mpr nu)) (sq_pos_of_pos (norm_pos_iff.mpr nv)),?_⟩
  obtain ⟨a,b⟩:=spinMark_chart_change (spinMark_local_derivative f p y dy dz)
  rw [spinMark_det,spinMark_det,a,b]
  simp only [norm_mul,Complex.norm_conj,u,v]
  ring

theorem spinMark_orientation_open (f:Y→Z) (smooth:ContMDiff Rp Rp ∞ f) (s:ℝ) :
    IsOpen {y | 0<s*LinearMap.det (spinMarkDerivative f y).toLinearMap} := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have valid : ∀ᶠ y in 𝓝 p, y∈(chartAt ℂ p).source ∧ f y∈(chartAt ℂ (f p)).source :=
    Filter.Eventually.and ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source _ _))
    (smooth.continuous.continuousAt ((chartAt ℂ (f p)).open_source.mem_nhds (mem_chart_source _ _)))
  have cmp (y:Y) (h:y∈(chartAt ℂ p).source ∧ f y∈(chartAt ℂ (f p)).source) :
      0<s*LinearMap.det (spinMarkLocalDerivative f p y).toLinearMap ↔ 0<s*LinearMap.det (spinMarkDerivative f y).toLinearMap := by
    obtain ⟨c,cp,eq⟩:=spinMark_local_det_factor f p y h.1 h.2
    rw [eq,mul_left_comm,mul_pos_iff_of_pos_left cp]
  have cp:ContinuousAt (spinMarkLocalDerivative f p) p := ((smooth p).mfderiv_const (by simp : ∞+1≤∞)).continuousAt
  have hpos:0<s*LinearMap.det (spinMarkLocalDerivative f p p).toLinearMap :=
    (cmp p ⟨mem_chart_source _ _,mem_chart_source _ _⟩).mpr hp
  have cs:ContinuousAt (fun y=>s*LinearMap.det (spinMarkLocalDerivative f p y).toLinearMap) p:=
    continuousAt_const.mul (ContinuousLinearMap.continuous_det.continuousAt.comp cp)
  filter_upwards [valid,cs (Ioi_mem_nhds hpos)] with y hy pos using (cmp y hy).mp pos

omit [IsManifold Cp ω Y] [IsManifold Cp ω Z] in
theorem spinMark_det_ne_zero (M:Y ≃ₘ^∞⟮Rp,Rp⟯ Z) (p:Y) :
    LinearMap.det (spinMarkDerivative M p).toLinearMap≠0 := by
  have eq:(spinMarkDerivative M.symm (M p)).toLinearMap.comp (spinMarkDerivative M p).toLinearMap=LinearMap.id := by
    ext w
    have chain:=mfderiv_comp_apply p (M.symm.contMDiff.mdifferentiable (by simp) (M p))
      (M.contMDiff.mdifferentiable (by simp) p) w
    have idf:(M.symm : Z→Y) ∘ (M:Y→Z)=id := funext M.symm_apply_apply
    rw [idf,mfderiv_id] at chain
    exact chain.symm
  have eq':=congrArg LinearMap.det eq
  rw [LinearMap.det_comp,LinearMap.det_id] at eq'
  exact right_ne_zero_of_mul_eq_one eq'

theorem spinMark_orientation_constant [PreconnectedSpace Y] (M:Y ≃ₘ^∞⟮Rp,Rp⟯ Z) :
    (∀ p,0<LinearMap.det (spinMarkDerivative M p).toLinearMap) ∨
      (∀ p,LinearMap.det (spinMarkDerivative M p).toLinearMap<0) := by
  let P: Set Y := {p | 0<LinearMap.det (spinMarkDerivative M p).toLinearMap}
  have op:IsOpen P:=by simpa [P] using spinMark_orientation_open M M.contMDiff 1
  have neg:Pᶜ={p | 0< -1*LinearMap.det (spinMarkDerivative M p).toLinearMap} := by
    ext p
    change (¬ 0<LinearMap.det (spinMarkDerivative M p).toLinearMap) ↔ _
    simp only [Set.mem_ofPred_eq,neg_one_mul,Left.neg_pos_iff]
    exact ⟨fun h=>lt_of_le_of_ne (le_of_not_gt h) (spinMark_det_ne_zero M p),fun h=>not_lt_of_gt h⟩
  have negop:IsOpen Pᶜ:=neg ▸ spinMark_orientation_open M M.contMDiff (-1)
  rcases isClopen_iff.mp ⟨isOpen_compl_iff.mp negop,op⟩ with empty|full
  · right
    intro p
    have no:p∉P:=by rw [empty];exact notMem_empty _
    exact lt_of_le_of_ne (le_of_not_gt no) (spinMark_det_ne_zero M p)
  · left
    intro p
    exact (show p∈P from full ▸ mem_univ p)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinMark_orientation_constant
