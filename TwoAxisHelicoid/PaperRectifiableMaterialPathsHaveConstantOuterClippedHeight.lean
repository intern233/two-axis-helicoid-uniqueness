import TwoAxisHelicoid.PaperClippedHeightVariationOnLipschitzCurves
import TwoAxisHelicoid.PaperNoncoreOriginalOuterHalfspaceUniformGauss
import TwoAxisHelicoid.PaperRectifiableOriginalMaterialPath
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped RealInnerProductSpace unitInterval NNReal ENNReal

/-- At the original physical scales uniform convergence of the Gauss lines in
the closed upper halfspace forces every uniformly rectifiable material path
from a bounded point to have negligible oscillation of clipped height. No
smoothness of the path and no confinement in the upper halfspace are required. -/
theorem outer_gauss_forces_clipped_height_control_on_rectifiable_paths
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    (a:ℕ→ℝ)(ap:∀i,0<a i)(n:E3):
    let X:=coordinateToEuclidean ∘ s.position
    (∀K:Set E3,IsCompact K→(∀x∈K,1≤ inner ℝ x n)→∀ε>0,∀ᶠ i:ℕ in atTop,∀q:s.carrier,
       a i • X q∈K→‖N (X q)-n‖<ε ∨ ‖N (X q)+n‖<ε)→
    ∀(C:ℝ)(B:ℝ≥0)(ε:ℝ),0<ε→∀ᶠ i:ℕ in atTop,∀γ:C(unitInterval,s.carrier),
      ‖a i • X (γ 0)‖≤C→eVariationOn (fun t=>a i • X (γ t)) univ≤(B:ℝ≥0∞)→
      ∀t:unitInterval,|max (inner ℝ (a i • X (γ t)) n) 1-max (inner ℝ (a i • X (γ 0)) n) 1|<ε:=by
  intro X all C B ε ep
  let K:Set E3:=closedBall 0 (C+B) ∩ {x|1≤ inner ℝ x n}
  have ck:IsCompact K:=(isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (continuous_id.inner continuous_const))
  let η:=ε/((B:ℝ)+1)
  have denom:0<(B:ℝ)+1:=by positivity
  have hp:0<η:=div_pos ep denom
  filter_upwards [all K ck (fun _ h=>h.2) η hp] with i good γ start len t
  let Y:s.carrier→E3:=fun q=>a i • X q
  have emb:IsEmbedding Y:=(Homeomorph.smulOfNeZero (a i) (ap i).ne').isEmbedding.comp
      (surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding)
  obtain ⟨f,f0,trace,lf⟩:=rectifiable_material_path_lipschitz_trace emb γ B len
  obtain ⟨u,ueq⟩:γ t∈range f:=trace ▸ ⟨t,rfl⟩
  let k:ℝ→unitInterval:=fun w=>projIcc 0 1 zero_le_one ((u:ℝ)*w)
  have lu:LipschitzWith 1 (fun w:ℝ=>(u:ℝ)*w):=by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    simp only [Real.dist_eq,←mul_sub,abs_mul,abs_of_nonneg u.2.1,NNReal.coe_one,one_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) u.2.2
  have lk:LipschitzWith 1 k:=by
    apply LipschitzWith.of_dist_le_mul
    intro w v
    exact ((LipschitzWith.projIcc (zero_le_one:(0:ℝ)≤1)).dist_le_mul ((u:ℝ)*w) ((u:ℝ)*v)).trans
      (by simpa only [NNReal.coe_one,one_mul] using lu.dist_le_mul w v)
  have k0:k 0=0:=by simp [k,projIcc_left]
  have k1:k 1=u:=by simp [k,projIcc_of_mem _ u.2]
  let Z:ℝ→E3:=fun w=>Y (f (k w))
  have lz:LipschitzWith B Z:=by
    apply LipschitzWith.of_dist_le_mul
    intro w v
    exact (lf.dist_le_mul (k w) (k v)).trans (mul_le_mul_of_nonneg_left
      (by simpa only [NNReal.coe_one,one_mul] using lk.dist_le_mul w v) B.2)
  have phys(w:ℝ):(a i)⁻¹ • Z w=X (f (k w)):=by
    dsimp [Z,Y];rw [smul_smul,inv_mul_cancel₀ (ap i).ne',one_smul]
  have mat(w:ℝ):(a i)⁻¹ • Z w∈s.image:=phys w ▸ ⟨f (k w),rfl⟩
  have z0:Z 0=Y (γ 0):=by simp only [Z,k0,f0]
  have z1:Z 1=Y (γ t):=by simp only [Z,k1,ueq]
  have cut:=clipped_height_variation_of_unoriented_normals Z (fun w=>N ((a i)⁻¹ • Z w)) n lz hp.le
    (fun _ _ d=>geometric_normal_perpendicular_to_scaled_real_curve normal (ap i) Z mat d) (by
      intro w hw gt
      have mv:=lz.dist_le_mul w 0
      rw [Real.dist_eq,sub_zero,abs_of_nonneg hw.1] at mv
      have tri:=dist_triangle (Z w) (Z 0) 0
      simp only [dist_zero_right] at tri
      have init:‖Z 0‖≤C:=z0 ▸ start
      have one:(B:ℝ)*w≤(B:ℝ):=mul_le_of_le_one_right B.2 hw.2
      have bd:‖Z w‖≤C+B:=by linarith only [tri,mv,one,init]
      have mem:Z w∈K:=⟨by simpa only [mem_closedBall,dist_zero_right] using bd,(real_inner_comm _ _).trans_ge gt.le⟩
      have g:=good (f (k w)) mem
      rw [phys];exact g.imp le_of_lt le_of_lt)
  rw [z0,z1,real_inner_comm (Y (γ t)) n,real_inner_comm (Y (γ 0)) n] at cut
  apply cut.trans_lt
  have id:η*((B:ℝ)+1)=ε:=div_mul_cancel₀ _ denom.ne'
  linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.outer_gauss_forces_clipped_height_control_on_rectifiable_paths
