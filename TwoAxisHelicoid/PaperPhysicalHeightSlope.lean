import TwoAxisHelicoid.SpatialNormalGraphDerivativeLimit
import TwoAxisHelicoid.PaperStatements

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology ContDiff RealInnerProductSpace

/-- A continuous graph of actual surface points becomes smooth and its slope is controlled explicitly by the true unoriented angle and the height; no derivatives of the moving point labels are inputs. -/
theorem smooth_height_and_slope_from_physical_normal {M:Type*} [TopologicalSpace M]
    {X V:ℂ→E3} {Y:M→E3} {f:ℂ→M} {u:ℂ→ℝ} {z:ℂ} {m:E3}
    (a:OpenPartialHomeomorph M ℂ) (inside:f z∈a.source)
    (sx:ContDiffAt ℝ ∞ X z) (sv:ContDiffAt ℝ ∞ V z) (sy:ContDiffAt ℝ ∞ (Y ∘ a.symm) (a (f z)))
    (reg:Injective (fderiv ℝ (Y ∘ a.symm) (a (f z)))) (perp:∀ w,⟪fderiv ℝ (Y ∘ a.symm) (a (f z)) w,m⟫=0)
    (um:‖m‖=1) (uv:‖V z‖=1) (ref:∀ w,⟪fderiv ℝ X z w,V z⟫=0)
    (near:coreNormalDistance m (V z)<1/2) (cf:ContinuousAt f z) (cu:ContinuousAt u z)
    (graph:Y ∘ f=ᶠ[𝓝 z] fun w=>X w+u w • V w):
    ContDiffAt ℝ ∞ u z ∧ ContDiffAt ℝ ∞ (Y ∘ f) z ∧
    ‖fderiv ℝ u z‖≤2*(coreNormalDistance m (V z)*‖fderiv ℝ X z‖+|u z| *‖fderiv ℝ V z‖) := by
  obtain ⟨_,su,sc,ort⟩:=transverse_graph_regular_in_moving_chart a (by simp : (∞:ℕ∞ω)≠0) inside sx sv sy
    reg perp um (near.trans (by norm_num)) cu cf graph
  obtain ⟨n,sg,unit,d⟩:∃ n:E3,(n=m ∨ n= -m) ∧ ‖n‖=1 ∧ ‖n-V z‖=coreNormalDistance m (V z):=by
    by_cases h:‖m-V z‖≤‖m+V z‖
    · exact ⟨m,Or.inl rfl,um,(min_eq_left h).symm⟩
    · exact ⟨-m,Or.inr rfl,by simpa only [norm_neg] using um,by rw [coreNormalDistance,min_eq_right (le_of_not_ge h),show -m-V z= -(m+V z) by abel,norm_neg]⟩
  have no (w:ℂ):⟪n,fderiv ℝ (Y ∘ f) z w⟫=0:=by
    rcases sg with s|s
    · rw [s,real_inner_comm,ort]
    · rw [s,inner_neg_left,real_inner_comm,ort,neg_zero]
  have slo:=core_sheet_height_slope (sx.differentiableAt (by simp)) (sv.differentiableAt (by simp))
    (su.differentiableAt (by simp)) graph uv (fun w=>(real_inner_comm _ _).trans (ref w))
    unit no (d ▸ near.le)
  exact ⟨su,sc,by rwa [d] at slo⟩

end TwoAxisHelicoid.Paper
