import TwoAxisHelicoid.TwoAxisLeafDoubleSheet
import TwoAxisHelicoid.RegularChartNormalStability
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace
noncomputable section

theorem double_normal_sheets_of_pointwise_sign {s:PaperSurface} {N M:s.carrier→E3}
    (choice:∀ q,N q=M q ∨ N q= -M q) {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3} {x:E3}
    (h:HasDoubleNormalSheets s N a l S L x):HasDoubleNormalSheets s M a l S L x:=by
  classical
  obtain ⟨inL,p,q,t,position,scale,segments⟩:=h
  let u:=fun j=>if N (p j)=M (p j) then t j else -t j
  have size (j:ℕ):‖u j‖=‖t j‖:=by dsimp [u];split <;> simp
  have scales:Tendsto u (l:Filter ℕ) (𝓝 0):=by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [size,norm_zero] using scale.norm
  refine ⟨inL,p,q,u,position,scales,?_⟩
  filter_upwards [segments] with j seg
  have vec:u j • M (p j)=t j • N (p j):=by
    dsimp [u]
    split <;> rename_i eq
    · rw [eq]
    · rw [(choice (p j)).resolve_left eq,neg_smul,smul_neg]
  exact ⟨fun h=>seg.1 (norm_eq_zero.mp (by rw [←size,h,norm_zero])),by rw [vec];exact seg.2⟩

theorem actual_double_normal_sheets_independent_of_oriented_unit_normal {s:PaperSurface}
    {N M:s.carrier→E3} (nu:∀ q,‖N q‖=1) (mu:∀ q,‖M q‖=1)
    (np:∀ q v,⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v),N q⟫_ℝ=0)
    (mp:∀ q v,⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v),M q⟫_ℝ=0)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3} {x:E3} :
    HasDoubleNormalSheets s N a l S L x ↔ HasDoubleNormalSheets s M a l S L x:=by
  have sg (q:s.carrier):N q=M q ∨ N q= -M q:=by
    let T:=coordinateToEuclidean.comp (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q))
    have inj:Injective T:=surfaceCartesianEquiv.symm.injective.comp ((s.regular_charts q _ ((chartAt ℂ q).map_source (mem_chart_source ℂ q))).2)
    exact regular_plane_unit_normal_choices inj (mu q) (nu q) (mp q) (np q)
  refine ⟨double_normal_sheets_of_pointwise_sign sg,double_normal_sheets_of_pointwise_sign (fun q=>?_)⟩
  rcases sg q with h|h
  · exact Or.inl h.symm
  · exact Or.inr (by rw [h,neg_neg])
end
end TwoAxisHelicoid.Paper
