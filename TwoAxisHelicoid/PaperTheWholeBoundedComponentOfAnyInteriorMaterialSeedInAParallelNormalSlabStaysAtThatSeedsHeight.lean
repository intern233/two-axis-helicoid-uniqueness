import TwoAxisHelicoid.PaperMaterialPointsInsideAParallelNormalSlabCarryArbitrarilyLargeProjectionDisksAtTheirOwnHeight
import TwoAxisHelicoid.PaperOuterPhysicalDisksAtEveryMaterialPoint
import TwoAxisHelicoid.PaperMaterialPathsTrappedByTheirTangentSections
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology unitInterval NNReal ENNReal RealInnerProductSpace
/-- All material points of the same bounded ambient component as a seed strictly
inside a slab remain at its height, provided the true normals flatten on that slab. -/
theorem parallel_normals_on_a_finite_slab_trap_the_entire_bounded_original_material_component_of_each_interior_seed
    {ι:Type*}(f:Filter ι){u₀ u₁:ℝ}(order:u₀≤u₁)(s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    (a:ι→ℝ)(ap:∀i,0<a i){n:E3}(unit:‖n‖=1):
    let X:=coordinateToEuclidean ∘ s.position
    (∀K:Set E3,IsCompact K→(∀x∈K,u₀≤ inner ℝ x n ∧ inner ℝ x n≤u₁)→∀ε>0,∀ᶠ i in f,∀q:s.carrier,
       a i • X q∈K→‖N (X q)-n‖<ε ∨ ‖N (X q)+n‖<ε)→
    ∀A δ ε:ℝ,0<δ→0<ε→∀ᶠ i in f,∀p:s.carrier,let Y:=fun q=>a i • X q
      let m:=N (X p)
      let V:=connectedComponentIn (Y ⁻¹' ball 0 A) p
      let P:=fun q=>fixedNormalProjection m (Y q-Y p)
      ‖Y p‖<A→u₀+δ≤ inner ℝ (Y p) n→inner ℝ (Y p) n≤u₁-δ→
        InjOn P V ∧ ∀q∈V,|inner ℝ (Y q) n-inner ℝ (Y p) n|<ε ∧ ‖N (X q)-m‖<ε ∧
          ∃γ:C(unitInterval,s.carrier),γ 0=p ∧ γ 1=q ∧
            eVariationOn (fun t=>Y (γ t)) univ≤ENNReal.ofReal (4*(1+2*|A|)) ∧
            ∀t,dist (Y (γ t)) (Y p)≤4*(1+2*|A|) ∧ |inner ℝ (Y (γ t)) n-inner ℝ (Y p) n|<ε:=by
  intro X all A δ ε dp ep
  let T:=1+2*|A|
  have tp:0<T:=by dsimp [T];positivity
  let e:=min ε (1/4:ℝ)
  have ee:0<e:=lt_min ep (by norm_num)
  filter_upwards [parallel_material_normals_in_a_single_finite_slab_give_actual_large_projection_disks_at_every_interior_seed f order s normal a ap unit all A T δ e tp dp ee] with i row p Y m V P hp high below
  obtain ⟨f,f0,fc,graph⟩:=row p hp.le high below
  have unitM:‖m‖=1:=normal.unit _ ⟨p,rfl⟩
  have trans(u:E3)(hu:u∈ball 0 T)(ort:inner ℝ u m=0):
      fixedNormalProjection m (Y (f u)-Y p)=u ∧ 0 < |inner ℝ m (N (X (f u)))|:=by
    obtain ⟨pr,_,turn,_⟩:=graph u hu ort
    have near:=abs_le.mp (unit_normal_close_implies_lift_cutoff unitM (turn.le.trans (min_le_right _ _)))
    exact ⟨pr,lt_of_lt_of_le (by linarith only [near.1] : 0 < inner ℝ m (N (X (f u)))) (le_abs_self _)⟩
  let _ : LocallyPathConnectedSpace s.carrier:=ChartedSpace.locallyPathConnectedSpace ℂ _
  have yc:Continuous Y:=(coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous).const_smul (a i)
  have op:IsOpen V:=(isOpen_ball.preimage yc).connectedComponentIn
  have root:p∈V:=mem_connectedComponentIn (mem_ball_zero_iff.mpr hp)
  have paths:=op.isConnected_iff_isPathConnected.mp ⟨⟨p,root⟩,isPreconnected_connectedComponentIn⟩
  have parameter(q:s.carrier)(hq:q∈V):∃u∈ball 0 T,inner ℝ u m=0 ∧ f u=q:=by
    obtain ⟨γ,stays⟩:=paths.joinedIn p root q hq
    have bound(t:unitInterval):dist (Y (γ t)) (Y p)<T:=by
      have near:=mem_ball_zero_iff.mp (connectedComponentIn_subset (Y ⁻¹' ball 0 A) p (stays t))
      have tri:=dist_triangle (Y (γ t)) 0 (Y p)
      rw [dist_zero_right,dist_zero_left] at tri
      dsimp [T];linarith only [tri,near,hp,le_abs_self A]
    obtain ⟨u,hu,ort,hit⟩:=(true_tangent_section_traps_all_continuous_material_paths s normal (ap i) p unitM f f0 fc trans γ.toContinuousMap γ.source bound) 1
    exact ⟨u,hu,ort,(show f u=γ 1 from hit).trans γ.target⟩
  have inv:LeftInvOn f P V:=by
    intro q hq
    obtain ⟨u,hu,ort,hit⟩:=parameter q hq
    have pr:P q=u:=hit ▸ (trans u hu ort).1
    rw [pr,hit]
  refine ⟨inv.injOn,?_⟩
  intro q hq
  obtain ⟨u,hu,ort,rfl⟩:=parameter q hq
  obtain ⟨_,delta,direction,γ,h0,h1,length,full⟩:=graph u hu ort
  exact ⟨delta.trans_le (min_le_left _ _),direction.trans_le (min_le_left _ _),γ,h0,h1,length,
    fun t=>⟨(full t).1,(full t).2.trans_le (min_le_left _ _)⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.parallel_normals_on_a_finite_slab_trap_the_entire_bounded_original_material_component_of_each_interior_seed
