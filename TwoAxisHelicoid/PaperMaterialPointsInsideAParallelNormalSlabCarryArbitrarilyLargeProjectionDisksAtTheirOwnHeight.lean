import TwoAxisHelicoid.PaperActualRectifiablePathsHaveVanishingClippedHeightOscillationUsingOnlyParallelNormalsOnOneFiniteSlab
import TwoAxisHelicoid.PaperScaledRadialLiftsWithActualLengthBound
import TwoAxisHelicoid.PaperRadialLiftProjectionInNearlyConstantGaussDirection
import TwoAxisHelicoid.PaperRectifiableMaterialPathsHaveConstantOuterClippedHeight
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology unitInterval NNReal ENNReal RealInnerProductSpace

/-- Points in a compact interior height interval have arbitrarily large normalized
projection disks at their own original height if the material normals tend to parallel
only on the enclosing slab. -/
theorem parallel_material_normals_in_a_single_finite_slab_give_actual_large_projection_disks_at_every_interior_seed
    {ι:Type*}(f:Filter ι){u₀ u₁:ℝ}(order:u₀≤u₁)(s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    (a:ι→ℝ)(ap:∀i,0<a i){n:E3}(unit:‖n‖=1):
    let X:=coordinateToEuclidean ∘ s.position
    (∀K:Set E3,IsCompact K→(∀x∈K,u₀≤ inner ℝ x n ∧ inner ℝ x n≤u₁)→∀ε>0,∀ᶠ i in f,∀q:s.carrier,
       a i • X q∈K→‖N (X q)-n‖<ε ∨ ‖N (X q)+n‖<ε)→
    ∀A T δ ε:ℝ,0<T→0<δ→0<ε→∀ᶠ i in f,∀p:s.carrier,let Y:=fun q=>a i • X q
      let m:=N (X p)
      ‖Y p‖≤A→u₀+δ≤ inner ℝ (Y p) n→inner ℝ (Y p) n≤u₁-δ→∃f:E3→s.carrier,f 0=p ∧ ContinuousOn f (ball 0 T) ∧
        ∀u∈ball 0 T, inner ℝ u m=0→fixedNormalProjection m (Y (f u)-Y p)=u ∧
          |inner ℝ (Y (f u)) n-inner ℝ (Y p) n|<ε ∧ ‖N (X (f u))-m‖<ε ∧
          ∃γ:C(unitInterval,s.carrier),γ 0=p ∧ γ 1=f u ∧
            eVariationOn (fun t=>Y (γ t)) univ≤ENNReal.ofReal (4*T) ∧
            ∀t,dist (Y (γ t)) (Y p)≤4*T ∧ |inner ℝ (Y (γ t)) n-inner ℝ (Y p) n|<ε:=by
  intro X all A T δ ε tp dp ep
  let K:Set E3:=closedBall 0 (A+4*T) ∩ {z|u₀≤ inner ℝ z n ∧ inner ℝ z n≤u₁}
  have ck:IsCompact K:=(isCompact_closedBall _ _).inter_right (isClosed_Icc.preimage (continuous_id.inner (𝕜:=ℝ) (continuous_const (y:=n))))
  let r:=min (ε/3) (1/10:ℝ)
  have rp:0<r:=lt_min (by positivity) (by norm_num)
  have rsmall:r≤1/10:=min_le_right _ _
  have re:2*r<ε:=by linarith only [min_le_left (ε/3) (1/10:ℝ),ep]
  let b:ℝ≥0:=⟨4*T,by positivity⟩
  have ctrl:=slab_gauss_forces_doubly_clipped_height_control_on_rectifiable_material_paths f order s normal a ap n all A b (min δ ε) (lt_min dp ep)
  obtain ⟨nc,un,_⟩:=original_geometric_normal_in_physical_chart s rfl normal
  filter_upwards [ctrl,all K ck (fun _ h=>h.2) r rp] with i row directions p Y m init high below
  obtain ⟨F,f0,fc,der,paths⟩:=original_surface_scaled_radial_lifts_with_variation s normal (ap i) p tp
  have unitM:‖m‖=1:=un p
  have part(u:E3)(hu:u∈ball 0 T):
      (∀t:unitInterval,|inner ℝ (Y (F u t)) n-inner ℝ (Y p) n|<ε) ∧
      ∀t:unitInterval,‖N (X (F u t))-m‖<2*r:=by
    obtain ⟨curve,len,reach⟩:=paths u hu
    let γ:C(unitInterval,s.carrier):=⟨_,curve⟩
    have root:γ 0=p:=f0 u
    have length:eVariationOn (fun t=>Y (γ t)) univ≤(b:ℝ≥0∞):=len.trans_eq (by change ENNReal.ofReal (b:ℝ)=(b:ℝ≥0∞);simp)
    have clip:=row γ (root ▸ init) length
    have ht(t:unitInterval):(u₀< inner ℝ (Y (F u t)) n ∧ inner ℝ (Y (F u t)) n<u₁) ∧
        |inner ℝ (Y (F u t)) n-inner ℝ (Y p) n|<ε:=by
      let v:=inner ℝ (Y (F u t)) n
      let base:=inner ℝ (Y p) n
      have cut:=clip t
      change |min (max v u₀) u₁-min (max (inner ℝ (Y (F u 0)) n) u₀) u₁|< min δ ε at cut
      rw [f0] at cut
      have lowerBase:u₀≤ inner ℝ (Y p) n:=by linarith only [high,dp]
      have upperBase:inner ℝ (Y p) n≤u₁:=by linarith only [below,dp]
      rw [max_eq_left lowerBase,min_eq_left upperBase] at cut
      change |min (max v u₀) u₁-base|< min δ ε at cut
      change u₀+δ≤base at high
      change base≤u₁-δ at below
      have lower:u₀<v:=by
        by_contra! low
        rw [max_eq_right low,min_eq_left order] at cut
        linarith only [(abs_lt.mp cut).1,high,min_le_left δ ε]
      have top:v<u₁:=by
        by_contra! big
        rw [min_eq_right (big.trans (le_max_left _ _))] at cut
        linarith only [(abs_lt.mp cut).2,below,min_le_left δ ε]
      rw [max_eq_left lower.le,min_eq_left top.le] at cut
      exact ⟨⟨lower,top⟩,cut.trans_le (min_le_right _ _)⟩
    have point(t:unitInterval):Y (F u t)∈K:=by
      have near:=dist_triangle (Y (F u t)) (Y p) 0
      rw [dist_zero_right,dist_zero_right] at near
      exact ⟨mem_closedBall_zero_iff.mpr (by linarith only [near,reach t,init]),(ht t).1.1.le,(ht t).1.2.le⟩
    let V:=fun t:unitInterval=>N (X (F u t))
    have continuous:Continuous V:=nc.comp curve
    have both(t:unitInterval):‖V t-n‖<r ∨ ‖V t+n‖<r:=directions _ (point t)
    refine ⟨fun t=>(ht t).2,?_⟩
    intro t
    have turn:=continuous_nearby_gauss_lines_have_small_oriented_diameter continuous unit (rsmall.trans (by norm_num)) both 0 t
    change ‖N (X (F u t))-N (X (F u 0))‖<2*r at turn
    rwa [f0] at turn
  have center:F 0 1=p:=by
    have constant(t:ℝ)(ht:t∈Icc (0:ℝ) 1):HasDerivAt (Y ∘ F 0) 0 t:=by simpa only [map_zero] using der 0 t ht
    have bd:=norm_image_sub_le_of_norm_deriv_le_segment' (fun t ht=>(constant t ht).hasDerivWithinAt)
      (C:=0) (fun _ _=>by simp) 1 (right_mem_Icc.mpr zero_le_one)
    have ident:Y (F 0 1)=Y (F 0 0):=sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa only [Function.comp_apply,zero_mul] using bd))
    have emb:IsEmbedding Y:=(Homeomorph.smulOfNeZero (a i) (ap i).ne').isEmbedding.comp
      (surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding)
    exact (emb.injective ident).trans (f0 0)
  refine ⟨fun u=>F u 1,center,fc,?_⟩
  intro u hu tangent
  obtain ⟨ht,turn⟩:=part u hu
  have pr:=radial_lift_displacement_projects_exactly unitM tangent (der u) (fun t h=>(turn ⟨t,h⟩).le.trans (by linarith only [rsmall]))
  change fixedNormalProjection m (Y (F u 1)-Y (F u 0))=u at pr
  rw [f0] at pr
  obtain ⟨curve,len,reach⟩:=paths u hu
  exact ⟨pr,ht 1,(turn 1).trans re,⟨_,curve⟩,f0 u,rfl,len,fun t=>⟨reach t,ht t⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.parallel_material_normals_in_a_single_finite_slab_give_actual_large_projection_disks_at_every_interior_seed
