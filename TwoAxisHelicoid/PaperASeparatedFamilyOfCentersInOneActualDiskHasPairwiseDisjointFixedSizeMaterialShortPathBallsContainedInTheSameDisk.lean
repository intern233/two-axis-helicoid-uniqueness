import TwoAxisHelicoid.PaperOneActualTransverselyCutDiskOnANonzeroFaceOfEveryBoundedNonflatOriginalLeafContainsArbitrarilyManyMutuallyDistantHighCurvatureMacroscopicSpiralCores
import TwoAxisHelicoid.PaperTwoShortMeasuredMaterialPathsFromOneSeedAdmitASingleLipschitzConcatenationRunningThroughThatSeed
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric
open scoped NNReal
private theorem stays_on_disk {M:Type*}[TopologicalSpace M](X:M→E3)(x:E3){r:ℝ}{p q u:M}
    (start:p∈connectedComponentIn (X ⁻¹' ball x r) u)(γ:Path p q){k:ℝ≥0}(lip:LipschitzWith k (X ∘ γ))
    (room:dist (X p) x+(k:ℝ)<r):∀t:unitInterval,γ t∈connectedComponentIn (X ⁻¹' ball x r) u:=by
  have interior:range γ⊆X ⁻¹' ball x r:=by
    rintro _ ⟨t,rfl⟩
    have dt:dist t (0:unitInterval)≤1:=by
      change |(t:ℝ)-0|≤1
      rw [sub_zero,abs_of_nonneg t.property.1]
      exact t.property.2
    have bound:=lip.dist_le_mul t 0
    change dist (X (γ t)) (X (γ 0))≤(k:ℝ)*dist t 0 at bound
    rw [γ.source] at bound
    exact mem_ball.mpr (by linarith only [dist_triangle (X (γ t)) (X p) x,bound,mul_le_mul_of_nonneg_left dt k.coe_nonneg,room])
  have all:range γ⊆connectedComponentIn (X ⁻¹' ball x r) p:=(isPreconnected_range γ.continuous).subset_connectedComponentIn γ.source_mem_range interior
  rw [←connectedComponentIn_eq start] at all
  exact fun t=>all (mem_range_self t)

/-- Actual paths of uniformly bounded physical speed from different specified centers cannot meet, and all these path balls lie in the very same raw spatial disk component. -/
theorem quantitative_intrinsic_separation_in_one_transverse_spatial_disk_produces_pairwise_disjoint_positive_radius_actual_material_path_balls_in_that_disk {M I:Type*}[TopologicalSpace M]
    (X:M→E3)(x:E3)(q:M)(r d b:ℝ)(v:I→M)
    (inside:∀j,v j∈connectedComponentIn (X ⁻¹' ball x r) q)(near:∀j,dist (X (v j)) x≤d)
    (room:d+2*b<r)
    (far:∀i j:I,i≠j → ∀γ:Path (v i) (v j),∀k:ℝ≥0,LipschitzWith k (X ∘ γ) →
      (∀t:unitInterval,γ t∈connectedComponentIn (X ⁻¹' ball x r) q) → 2*b<(k:ℝ)):
    (∀j:I,{w|HasShortPhysicalPath X (v j) w b}⊆connectedComponentIn (X ⁻¹' ball x r) q) ∧
    Pairwise (fun i j:I=>Disjoint {w|HasShortPhysicalPath X (v i) w b} {w|HasShortPhysicalPath X (v j) w b}):=by
  constructor
  · intro j w reach
    obtain ⟨γ,k,cap,lip⟩:=reach
    have all:=stays_on_disk X x (inside j) γ lip (by linarith only [near j,cap,room,k.coe_nonneg])
    simpa only [γ.target] using all 1
  intro i j ij
  apply disjoint_left.mpr
  intro w iw jw
  have both:=HasShortPhysicalPath.trans_double iw (HasShortPhysicalPath.reversed jw)
  obtain ⟨γ,k,cap,lip⟩:=both
  exact cap.not_gt (far i j ij γ k lip (stays_on_disk X x (inside i) γ lip (by linarith only [near i,cap,room])))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.quantitative_intrinsic_separation_in_one_transverse_spatial_disk_produces_pairwise_disjoint_positive_radius_actual_material_path_balls_in_that_disk
