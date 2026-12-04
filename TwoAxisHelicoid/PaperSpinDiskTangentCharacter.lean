import TwoAxisHelicoid.PaperSpinSaddleTangentCoordinates
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Bundle Manifold Metric SmoothPlanarSpin CategoryTheory
open scoped Topology ContDiff Manifold SmoothPlanarSpin
local notation "Rplane" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y→Type*) [∀b,TopologicalSpace (E b)] [∀b,AddCommGroup (E b)] [∀b,Module ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [ContMDiffVectorBundle ∞ ℂ E Rplane]
    (μ:Bundle.TotalSpace ℂ E→SurfaceCotangentTotal (Y:=Y)) (sq:IsSurfaceSpinSquare E μ)

theorem spin_disk_real_frame_character (c:PartialDiffeomorph Rplane Rplane Y ℂ ∞)
    {R:ℝ} (rp:0<R) (disk:c.target=ball 0 R) (d:geometricSingularH1 (c.target × PuncturedComplexSpinFiber)) :
    surfaceTangentSpinCharacter E μ sq (geometricSingularH1Map (spinCoordinateTangentInsertion c) d)=
      puncturedSpinParity (geometricSingularH1Map ContinuousMap.snd d) := by
  let _ : ContractibleSpace c.target := by rw [disk];exact (convex_ball ..).contractibleSpace ⟨0,mem_ball_self rp⟩
  let _ : Subsingleton (geometricSingularH1 c.target) := geometricSingularH1_subsingleton_of_simplyConnected
  let _ : PathConnectedSpace PuncturedComplexSpinFiber := isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_compl_singleton_of_one_lt_rank (by simp) (0:ℂ))
  let z:c.target:=⟨0,disk ▸ mem_ball_self rp⟩
  let v:PuncturedComplexSpinFiber:=⟨1,one_ne_zero⟩
  let F:=spinCoordinateTangentInsertion c
  let χ:=surfaceTangentSpinCharacter E μ sq
  let m:geometricSingularH1 PuncturedComplexSpinFiber ⟶ spinCoefficient :=
    geometricSingularH1Map (spinProductRight z) ≫ geometricSingularH1Map F ≫ χ
  have hit:∃u,m u=1 := by
    let A:=spinCoordinateTangentLinear c z
    let x:=F (z,v)
    have n : A v.val≠0 := fun h=>v.2 (A.injective (h.trans A.map_zero.symm))
    have nn (t:unitInterval):A.symm (tangentTurnPhase t • A v.val)≠0 :=
      fun e=>smul_ne_zero (inv_ne_zero (pow_ne_zero 2 (tangentTurnHalfPhase_nonzero t))) n (A.symm.injective (e.trans A.symm.map_zero.symm))
    let p:Path v v:={
      toFun:=fun t=>⟨A.symm (tangentTurnPhase t • A v.val),nn t⟩
      continuous_toFun:=(A.symm.continuous.comp (tangentTurnPhase_continuous.smul continuous_const)).subtype_mk _
      source':=by apply Subtype.ext;simp
      target':=by apply Subtype.ext;simp }
    have eq:((p.map (spinProductRight z).continuous).map F.continuous)=surfaceTangentFiberTurn x := by
      apply Path.ext; funext t
      apply Subtype.ext
      change (⟨c.symm z.val,A (A.symm (tangentTurnPhase t • A v.val))⟩ : TangentBundle 𝓘(ℂ) Y)=⟨c.symm z.val,tangentTurnPhase t • A v.val⟩
      rw [A.apply_symm_apply]
    refine ⟨geometricLoopHomologyClass p,?_⟩
    change χ (geometricSingularH1Map F (geometricSingularH1Map (spinProductRight z) (geometricLoopHomologyClass p)))=1
    rw [geometricLoopHomologyClass_map,geometricLoopHomologyClass_map,eq]
    exact surfaceTangentSpinCharacter_fiber E μ sq x
  have h:=geometric_H1_product_slices z v d
  rw [Subsingleton.elim (geometricSingularH1Map (ContinuousMap.fst : C(c.target × PuncturedComplexSpinFiber,c.target)) d) 0,map_zero,zero_add] at h
  change χ (geometricSingularH1Map F d)=_
  calc
    _ = m (geometricSingularH1Map ContinuousMap.snd d) := congrArg (fun j=>χ (geometricSingularH1Map F j)) h
    _ = _ := by rw [puncturedSpinParity_unique m hit]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_disk_real_frame_character
