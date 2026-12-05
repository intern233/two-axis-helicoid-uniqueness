import TwoAxisHelicoid.PaperFixedIdealJointSpatialGaussCluster
import TwoAxisHelicoid.PaperEscapingMaterialLimitFiber
import TwoAxisHelicoid.PaperNonzeroMaterialSamplesHaveRoundIdealLabels
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology

/-- A sample at a nonzero blowdown point determines its normalized original direction
and an oriented Gauss limit along the very same ultrafilter. -/
theorem actual_nonzero_material_limit_gives_a_joint_original_direction_and_Gauss_limit
    (s:PaperSurface){M:Set E3}(j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    (d:OpenPartialHomeomorph M ℂ)(core:IsCompact d.sourceᶜ){r R:ℝ}(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (a:ℕ→ℝ)(ap:∀i,0<a i)(l:Ultrafilter ℕ)(sh:Tendsto a (l:Filter ℕ) (𝓝 0))
    {x:E3}(nx:x≠0)(w:RoundEndIdealCircle r)
    (mark:(w:ℂ)∈materialLimitFiber l (fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)) (d ∘ j) x):
    ∃(p:ℕ→s.carrier)(b:E3),Tendsto (fun i=>a i • coordinateToEuclidean (s.position (p i))) (l:Filter ℕ) (𝓝 x) ∧
      Tendsto (fun i=>d (j (p i))) (l:Filter ℕ) (𝓝 (w:ℂ)) ∧
      Tendsto (fun i=>N (coordinateToEuclidean (s.position (p i)))) (l:Filter ℕ) (𝓝 b) ∧
      (‖x‖⁻¹ • x,b)∈idealJointSpatialGaussCluster d w N:=by
  let X:=coordinateToEuclidean ∘ s.position
  obtain ⟨p,px,pw⟩:=mark
  have actual:Tendsto (fun i=>a i • (j (p i):E3)) (l:Filter ℕ) (𝓝 x):=by simpa only [jp] using px
  have far:=nonzero_spatial_blowdown_samples_tendsto_cocompact ap sh nx actual
  have src:∀ᶠ i in (l:Filter ℕ),j (p i)∈d.source:=far (by simpa only [compl_compl] using core.compl_mem_cocompact)
  let Z:=fun i=>d (j (p i))
  have collar:Tendsto Z (l:Filter ℕ) (𝓝[{z:ℂ|r<‖z‖}] (w:ℂ)):=tendsto_nhdsWithin_iff.mpr
    ⟨pw,src.mono fun i h=>((Set.ext_iff.mp target _).mp (d.map_source h)).1⟩
  let n:=fun i=>N (X (p i))
  have unit:sphere (0:E3) 1∈l.map n:=by
    change ∀ᶠ i in (l:Filter ℕ),n i∈sphere 0 1
    apply Eventually.of_forall
    intro i
    apply mem_sphere_zero_iff_norm.mpr
    exact normal.unit _ (by rw [←show (j (p i):E3)=X (p i) from jp _];exact (j (p i)).property)
  obtain ⟨b,_,nb⟩:=(isCompact_sphere (0:E3) 1).ultrafilter_le_nhds' (l.map n) unit
  have nb':Tendsto n (l:Filter ℕ) (𝓝 b):=nb
  have dir:Tendsto (fun i=>‖X (p i)‖⁻¹ • X (p i)) (l:Filter ℕ) (𝓝 (‖x‖⁻¹ • x)):=by
    have cv: Tendsto (fun i=>‖a i • X (p i)‖⁻¹ • (a i • X (p i))) (l:Filter ℕ) (𝓝 (‖x‖⁻¹ • x)):=
      (px.norm.inv₀ (norm_ne_zero_iff.mpr nx)).smul px
    apply cv.congr'
    apply Eventually.of_forall
    intro i
    change ‖a i • X (p i)‖⁻¹ • (a i • X (p i))=‖X (p i)‖⁻¹ • X (p i)
    rw [norm_smul,Real.norm_of_nonneg (ap i).le,mul_inv_rev,smul_smul,mul_assoc,inv_mul_cancel₀ (ap i).ne',mul_one]
  have joint:Tendsto ((fun z:ℂ=>physicalDirectionGaussPair N (d.symm z:E3)) ∘ Z) (l:Filter ℕ) (𝓝 (‖x‖⁻¹ • x,b)):=by
    apply (dir.prodMk_nhds nb').congr'
    filter_upwards [src] with i h
    simp only [comp_apply,Z,d.left_inv h,jp,physicalDirectionGaussPair,X,n]
  exact ⟨p,b,px,pw,nb',MapClusterPt.of_comp collar joint.mapClusterPt⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_nonzero_material_limit_gives_a_joint_original_direction_and_Gauss_limit
