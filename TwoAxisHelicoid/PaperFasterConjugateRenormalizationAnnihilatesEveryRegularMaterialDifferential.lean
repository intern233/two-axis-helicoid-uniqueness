import TwoAxisHelicoid.PaperFlatUnorientedNormalsAnnihilateTheOriginalConjugateHeightDifferential
import TwoAxisHelicoid.PaperRescaledCompanionEuclideanSpeed
noncomputable section
namespace TwoAxisHelicoid.Paper
open Matrix Set Filter Function Topology Metric InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace
/-- When the conjugate scale is smaller than the position scale by a
factor tending to zero, the measured conjugate differential vanishes on
every regular original plaque, irrespective of its tangent plane. -/
theorem faster_renormalization_annihilates_every_original_regular_plaque_differential
    {s:PaperSurface}{a b:ℕ→ℝ}{l:Ultrafilter ℕ}{L:Set E3}{x:E3}(Q:ActualRegularLimitPatch s a l L x)
    {z:ℂ}(hz:z∈ball 0 (1/4096))(small:Tendsto a (l:Filter ℕ) (𝓝 0))(positive:∀i,0<a i)
    (faster:Tendsto b (l:Filter ℕ) (𝓝 0))(origin:coordinateToEuclidean (Q.position z)≠0)
    {K:Set s.carrier}(ck:IsCompact K)(Y R:s.carrier→Fin 3→ℝ)
    (law:∀ (p:ℂ→s.carrier)(u:ℂ),p u∉K → DifferentiableAt ℝ (s.position ∘ p) u →
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,
        fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖)
    (m:E3):
    let F:=fun i w=>b i*inner ℝ m (a i • coordinateToEuclidean (Y (Q.parameter i w)))
    ∀ε>0,∀ᶠ k : ℕ × ℂ in ((l:Filter ℕ) ×ˢ 𝓝 z),
      DifferentiableAt ℝ (F k.1) k.2 ∧ ‖fderiv ℝ (F k.1) k.2‖<ε:=by
  intro F ε ep
  let f:=(l:Filter ℕ) ×ˢ 𝓝 z
  let P:=fun i w=>a i • s.position (Q.parameter i w)
  let C:=fun i=>coordinateToEuclidean ∘ P i
  let V:=fun i=>coordinateToEuclidean ∘ fun w=>a i • Y (Q.parameter i w)
  let T:=innerSL ℝ m
  have pc:Tendsto (fun k:ℕ × ℂ=>P k.1 k.2) f (𝓝 (Q.position z)):=
    locally_uniform_joint_at_regular_point isOpen_ball Q.values hz (Q.analytic z hz).continuousAt
  have xc:Tendsto (fun k:ℕ × ℂ=>a k.1 • coordinateToEuclidean (s.position (Q.parameter k.1 k.2))) f (𝓝 (coordinateToEuclidean (Q.position z))):=by
    simpa only [P,Function.comp_def,map_smul] using coordinateToEuclidean.continuous.continuousAt.tendsto.comp pc
  have off:=joint_physical_seeds_escape_compact (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous) ck small origin Q.parameter xc
  have dom:∀ᶠ k : ℕ × ℂ in f,k.2∈ball (0:ℂ) (1/4096):=tendsto_snd.eventually (isOpen_ball.mem_nhds hz)
  have dpc:=locally_uniform_joint_at_regular_point isOpen_ball Q.derivatives hz (((Q.analytic z hz).contDiffAt (n:=2)).continuousAt_fderiv (by norm_num))
  let B:=‖fderiv ℝ Q.position z‖+1
  have db:∀ᶠ k:ℕ × ℂ in f,‖fderiv ℝ (P k.1) k.2‖<B:=dpc.norm.eventually (gt_mem_nhds (by dsimp [B];linarith))
  let D:=‖T‖*(‖coordinateToEuclidean‖*B)
  have b0:Tendsto (fun k:ℕ × ℂ=>b k.1) f (𝓝 0):=faster.comp tendsto_fst
  have bs:Tendsto (fun k:ℕ × ℂ=>‖b k.1‖*D) f (𝓝 0):=by simpa only [norm_zero,zero_mul] using b0.norm.mul (tendsto_const_nhds (x:=D))
  filter_upwards [off,dom,db,bs.eventually (gt_mem_nhds ep)] with k far inside bound tiny
  have dp:DifferentiableAt ℝ (P k.1) k.2:=Q.differentiable k.1 k.2 inside
  have dc:DifferentiableAt ℝ (C k.1) k.2:=coordinateToEuclidean.differentiableAt.comp _ dp
  obtain ⟨dv,speed⟩:=raw_rescaled_euclidean_companion_speed s.position Y R K law (positive k.1).ne' (Q.parameter k.1) far dc
  have vbound:‖fderiv ℝ (V k.1) k.2‖≤‖coordinateToEuclidean‖*B:=by
    refine (fderiv ℝ (V k.1) k.2).opNorm_le_bound (by dsimp [B];positivity) ?_
    intro h;rw [speed h]
    change ‖fderiv ℝ (coordinateToEuclidean ∘ P k.1) k.2 h‖≤_
    rw [fderiv_comp _ coordinateToEuclidean.differentiableAt dp,coordinateToEuclidean.fderiv,ContinuousLinearMap.comp_apply]
    calc _≤‖coordinateToEuclidean‖*‖fderiv ℝ (P k.1) k.2 h‖:=coordinateToEuclidean.le_opNorm _
         _≤‖coordinateToEuclidean‖*(‖fderiv ℝ (P k.1) k.2‖*‖h‖):=mul_le_mul_of_nonneg_left ((fderiv ℝ (P k.1) k.2).le_opNorm h) (norm_nonneg _)
         _≤(‖coordinateToEuclidean‖*B)*‖h‖:=by rw [mul_assoc];gcongr
  have df:=((T.hasFDerivAt.comp k.2 dv.hasFDerivAt).const_smul (b k.1))
  have eq:F k.1=b k.1 • (T ∘ V k.1):=funext fun w=>by
    change b k.1*inner ℝ m (a k.1 • coordinateToEuclidean (Y (Q.parameter k.1 w)))=b k.1*inner ℝ m (coordinateToEuclidean (a k.1 • Y (Q.parameter k.1 w)))
    rw [map_smul]
  rw [eq]
  refine ⟨df.differentiableAt,?_⟩
  rw [df.fderiv,norm_smul]
  exact (mul_le_mul_of_nonneg_left ((T.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left vbound (norm_nonneg _))) (norm_nonneg _)).trans_lt tiny
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.faster_renormalization_annihilates_every_original_regular_plaque_differential

