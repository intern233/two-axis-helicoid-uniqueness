import TwoAxisHelicoid.PaperPositiveDiskCMComponentScale
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Manifold Bundle
open scoped Topology ContDiff RealInnerProductSpace NNReal ENNReal Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
private local instance (N:TopologicalSpace.Opens ℂ) : LocallyCompactSpace N:=N.isOpen.locallyCompactSpace
private local instance (N:TopologicalSpace.Opens ℂ) : SigmaCompactSpace N:=by infer_instance
private local instance:PreconnectedSpace (cm1OpenDisk 1):=isPreconnected_iff_preconnectedSpace.mp (convex_ball (0:ℂ) 1).isPreconnected

/-- Curvature-scale bubbles selected near polar marks with diverging
relative curvature are arbitrarily far from the bounding plane at
their own scale, uniformly along the selected sequence. -/
theorem physical_polar_secondary_depth {D:Type*}(Z:D→E3)(K:D→ℝ)(p q:ℕ→D)(m:E3)
    (unit:‖m‖=1){κ:ℝ}(kp:0<κ)
    (cone:∀n,0<‖Z (p n)‖ ∧ κ*‖Z (p n)‖ < inner ℝ (Z (p n)) m)
    (pos:∀n,0<K (p n))
    (fine:Tendsto (fun n=>(K (p n))⁻¹/‖Z (p n)‖) atTop (𝓝 0))
    (grow:∀n,K (p n)≤K (q n))
    (close:∀n,dist (Z (q n)) (Z (p n))≤2*(K (p n))⁻¹)
    (B:ℝ):∀ᶠ n in atTop,(K (q n))⁻¹*B < inner ℝ (Z (q n)) m:=by
  let C:=|B|+3
  have cp:0<C:=by dsimp [C];linarith [abs_nonneg B]
  filter_upwards [fine.eventually (gt_mem_nhds (div_pos kp cp))] with n small
  have a:=pos n
  have b:=a.trans_le (grow n)
  have less:(K (p n))⁻¹*C<κ*‖Z (p n)‖:=by
    have h:=(div_lt_div_iff₀ (cone n).1 cp).mp small
    exact h
  have dh:=real_inner_le_norm (Z (p n)-Z (q n)) m
  rw [inner_sub_left,unit,mul_one,←dist_eq_norm,dist_comm] at dh
  have cmp:(K (q n))⁻¹*B≤(K (p n))⁻¹*|B|:=calc
    _ ≤ (K (q n))⁻¹*|B|:=mul_le_mul_of_nonneg_left (le_abs_self B) (inv_pos.mpr b).le
    _ ≤ _:=mul_le_mul_of_nonneg_right ((inv_le_inv₀ b a).mpr (grow n)) (abs_nonneg _)
  dsimp [C] at less
  nlinarith [(cone n).2,close n,inv_pos.mpr a]

/-- Every fixed multiple of a selected bubble's true curvature length
eventually admits the full spatial component estimate and a uniform
bound on intrinsic path lengths. -/
theorem growing_physical_bubble_components
    (Z:ℂ→E3)(geo:∀z∈complexUnitDisk,HarmonicAt Z z ∧
      (inner ℝ (fderiv ℝ Z z 1) (fderiv ℝ Z z I)=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) ∧ Injective (fderiv ℝ Z z))
    (emb:Topology.IsEmbedding (fun q:cm1OpenDisk 1=>Z q))
    (m:E3)(unit:‖m‖=1)
    (cl:∀z∈closure (range (fun q:cm1OpenDisk 1=>Z q)),0 < inner ℝ z m → z∈range (fun q:cm1OpenDisk 1=>Z q))
    (q:ℕ→cm1OpenDisk 1)
    (pos:∀n,0<surfaceCurvatureScale (physicalDiskCartesian Z) (q n))
    (room:∀B:ℝ,∀ᶠ n in atTop,(surfaceCurvatureScale (physicalDiskCartesian Z) (q n))⁻¹*B < inner ℝ (Z (q n)) m)
    (cap:∀(n:ℕ)(w:cm1OpenDisk 1),HasShortPhysicalPath (fun t:cm1OpenDisk 1=>Z t) (q n) w (((n:ℝ)+1)/surfaceCurvatureScale (physicalDiskCartesian Z) (q n)) →
      surfaceCurvatureScale (physicalDiskCartesian Z) w ≤2*surfaceCurvatureScale (physicalDiskCartesian Z) (q n)):
    let K:=surfaceCurvatureScale (physicalDiskCartesian Z)
    ∀R:ℝ,0<R → ∀ᶠ n in atTop,∀w∈connectedComponentIn ((fun t:cm1OpenDisk 1=>Z t) ⁻¹' ball (Z (q n)) (R/K (q n))) (q n),
      HasShortPhysicalPath (fun t:cm1OpenDisk 1=>Z t) (q n) w (cm4LemmaII21Radius 2 R/K (q n)) ∧ K w≤2*K (q n):=by
  intro K R rp
  obtain ⟨n₀,nat⟩:=exists_nat_ge (cm4LemmaII21Radius 2 R+1)
  filter_upwards [room (cmPhysicalDiskWindow 2 R),eventually_ge_atTop n₀] with n inside past
  have slack:cm4LemmaII21Radius 2 R+1≤(n:ℝ)+1:=by
    have cmp:(n₀:ℝ)≤(n:ℝ):=by exact_mod_cast past
    linarith
  have norm(r:ℝ):(K (q n))⁻¹*r=r/K (q n):=by rw [div_eq_inv_mul]
  have res:=positive_disk_scale_cm_component Z geo emb m unit cl (q n) (inv_pos.mpr (pos n)) rp inside slack
    (fun w short=>by
      rw [norm] at short ⊢
      exact (div_le_iff₀ (pos n)).mpr (cap n w short))
  rw [norm,norm] at res
  intro w hw
  obtain ⟨path,bound⟩:=res w hw
  exact ⟨path,(div_le_iff₀ (pos n)).mp (by rwa [norm] at bound)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_polar_secondary_depth
#print axioms TwoAxisHelicoid.Paper.growing_physical_bubble_components
