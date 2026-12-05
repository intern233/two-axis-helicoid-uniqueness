import TwoAxisHelicoid.PaperActualCoverNormalWindows
import TwoAxisHelicoid.PaperSingleFlatLeafPlaneExtension
import TwoAxisHelicoid.TwoAxisSlabFoliationOfFlatPlane

set_option maxHeartbeats 400000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

private theorem material_chart_derivative_perp {X:ℂ→Fin 3→ℝ}{z:ℂ}
    (reg:Injective (fderiv ℝ X z))(v:ℂ):inner ℝ (coordinateToEuclidean (fderiv ℝ X z v)) (euclideanUnitChartNormal X z)=0:=by
  let e:=OpenPartialHomeomorph.refl ℂ
  exact (chartEuclideanTangent_iff_unitNormal (F:=X) (e:=e) (z:=z) reg _).mp ⟨v,rfl⟩

/-- On the actual chosen limit patch, normal-fiber coordinates use a
single fixed sign of the flat plane normal in a neighborhood of its origin. -/
theorem actual_flat_leaf_plaque_has_a_constant_signed_normal_and_constant_height_germ
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    {m x:E3}{c:ℝ}(flat:IsFlatBlowdownPlane A m c)(xr:x∈L \ S)(xh:inner ℝ x m=c)
    (Q:ActualRegularLimitPatch s a l L x):
    ∃σ:ℝ,(σ=1 ∨ σ= -1) ∧ ∀ᶠ z in 𝓝 (0:ℂ),
      inner ℝ (coordinateToEuclidean (Q.position z)) m=c ∧ euclideanUnitChartNormal Q.position z=σ • m:=by
  let V:=euclideanUnitChartNormal Q.position
  let X:=coordinateToEuclidean ∘ Q.position
  have tang:=flat.2.2.2 x xr xh
  have ht:=A.leaf_contained_in_plane_of_constant_normal x m tang
  obtain ⟨r,rp,rd,_,leaves⟩:=A.leaf_contains_patch_nbhd xr (A.mem_leaf_self x) Q
  have data:∀ᶠ z in 𝓝 (0:ℂ),inner ℝ (X z) m=c ∧ (V z=m ∨ V z= -m):=by
    filter_upwards [ball_mem_nhds (0:ℂ) rp] with z hz
    have hzD:=ball_subset_ball rd hz
    have leaf:=(leaves z hz).1
    have rr:=A.leaf_subset_regular xr leaf
    have eq:=A.tangentPlane_eq_of_patch rr Q hzD rfl
    let D:=coordinateToEuclidean.comp (fderiv ℝ Q.position z)
    have di:Injective D:=surfaceCartesianEquiv.symm.injective.comp (Q.regular z hzD)
    have pm(v:ℂ):inner ℝ (D v) m=0:=tang (X z) leaf _ (eq ▸ (show fderiv ℝ Q.position z v∈(fderiv ℝ Q.position z).range from ⟨v,rfl⟩))
    have pv(v:ℂ):inner ℝ (D v) (V z)=0:=material_chart_derivative_perp (X:=Q.position) (z:=z) (Q.regular z hzD) v
    exact ⟨(ht _ leaf).trans xh,regular_plane_unit_normal_choices (T:=D) di flat.1 (euclideanUnitChartNormal_unit (Q.regular z hzD)) pm pv⟩
  have base:(0:ℂ)∈ball 0 (1/4096):=mem_ball_self (by norm_num)
  have cv:ContinuousAt V 0:=(euclideanUnitChartNormal_contDiffAt (Q.analytic 0 base).contDiffAt (Q.regular 0 base)).continuousAt
  have apart:m≠ -m:=by
    intro e
    have two:(2:ℝ) • m=0:=by rw [two_smul];exact (congrArg (fun t=>t+m) e).trans (neg_add_cancel _)
    have mz:m=0:=(smul_eq_zero.mp two).resolve_left (by norm_num)
    have :=flat.1;rw [mz,norm_zero] at this;norm_num at this
  rcases (mem_of_mem_nhds data).2 with pm|nm
  · have away:∀ᶠ z in 𝓝 (0:ℂ),V z≠ -m:=cv (isClosed_singleton.isOpen_compl.mem_nhds (show V 0≠ -m by rwa [pm]))
    exact ⟨1,Or.inl rfl,(data.and away).mono fun z h=>⟨h.1.1,by rw [one_smul];exact h.1.2.resolve_right h.2⟩⟩
  · have away:∀ᶠ z in 𝓝 (0:ℂ),V z≠m:=cv (isClosed_singleton.isOpen_compl.mem_nhds (show V 0≠m by rw [nm];exact apart.symm))
    exact ⟨-1,Or.inr rfl,(data.and away).mono fun z h=>⟨h.1.1,by rw [neg_one_smul];exact h.1.2.resolve_left h.2⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_flat_leaf_plaque_has_a_constant_signed_normal_and_constant_height_germ
