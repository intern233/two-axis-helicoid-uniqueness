import TwoAxisHelicoid.PaperAnyActualPhysicalLogarithmicSectionOfAGenuineHarmonicDiskWithAControlledHeightHasAContinuousSingleValuedConjugateWhoseGradientIsControlledByTheSameTrueHeight
import TwoAxisHelicoid.PaperOneVanishingMarkedHeightAndOneFinitePhysicalConjugateClusterOnItsActualTurnSubsequenceForceTheSameClusterAfterEveryBoundedRadialAndAngularDisplacement
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Metric InnerProductSpace Topology
open scoped Topology RealInnerProductSpace ContDiff
theorem the_actual_conjugate_cluster_at_the_marked_circle_of_an_arbitrary_embedded_harmonic_disk_persists_at_all_bounded_radial_and_angular_displacements_on_the_same_return_subsequence
    {n:E3}(unit:‖n‖=1)(Z:ℂ→E3)(Y:C(ℂ,E3))(φ:E3→ℝ)(F:ℂ→ℂ){R k K:ℝ}(rp:0<R)(kn:k≠0)(kp:0≤K)
    (emb:Topology.IsEmbedding (fun w:complexUnitDisk=>Z (w:ℂ)))
    (geo:∀w∈complexUnitDisk,HarmonicAt Z w ∧ (inner ℝ (fderiv ℝ Z w 1) (fderiv ℝ Z w I)=0 ∧ ‖fderiv ℝ Z w 1‖=‖fderiv ℝ Z w I‖) ∧ Injective (fderiv ℝ Z w))
    (af:AnalyticOnNhd ℂ F complexUnitDisk)
    (rep:∀w∈complexUnitDisk,(F w).re=innerSL ℝ n (Z w) ∧ (F w).im=φ (Z w))
    (land:∀t,Y t∈range (fun w:complexUnitDisk=>Z (w:ℂ))):
    let h(z:ℂ):=innerSL ℝ n (Y z)
    (∀z:ℂ,0<z.re → 0<z.im/k → concentrationPlaneProjection unit (Y z)=Complex.exp z*(R:ℂ) ∧ 0≤h z ∧ ContDiffAt ℝ ∞ h z ∧ ∀b:ℂ,|fderiv ℝ h z b|≤K*h z*‖b‖) →
    ∀(j:ℕ→ℕ),StrictMono j → ∀b:ℝ,Tendsto (fun i=>h ⟨0,k*(j i:ℝ)⟩) atTop (𝓝 0) →
    Tendsto (fun i=>φ (Y ⟨0,k*(j i:ℝ)⟩)) atTop (𝓝 b) →
    ∀{M:ℝ}(u t:ℕ→ℝ),(∀i,0<u i ∧ u i≤M ∧ t i∈Icc (0:ℝ) 1)→
    Tendsto (fun i=>φ (Y ⟨u (j i),k*((j i:ℝ)+t (j i))⟩)) atTop (𝓝 b):=by
  intro h all j inc b null cluster
  let U:Set ℂ:={z|0<z.re ∧ 0<z.im/k}
  have op:IsOpen U:=(isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_const (continuous_im.div_const k))
  have con:IsPreconnected U:=by
    rcases lt_or_gt_of_ne kn with neg|pos
    · have eq:U={z:ℂ|0<z.re}∩{z:ℂ|z.im<0}:=by ext z;change (0<z.re ∧ 0<z.im/k) ↔ _;simp only [div_pos_iff,not_lt_of_ge neg.le,neg,and_false,false_or,and_true,mem_inter_iff,mem_ofPred_eq]
      exact eq ▸ ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_lt 0)).isPreconnected
    · have eq:U={z:ℂ|0<z.re}∩{z:ℂ|0<z.im}:=by ext z;change (0<z.re ∧ 0<z.im/k) ↔ _;simp only [div_pos_iff_of_pos_right pos,mem_inter_iff,mem_ofPred_eq]
      exact eq ▸ ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have ch:Continuous h:=(innerSL ℝ n).continuous.comp Y.continuous
  obtain ⟨cv,rough⟩:=a_genuine_logarithmic_graph_in_any_embedded_harmonic_disk_transfers_the_full_relative_height_gradient_bound_to_its_single_physical_conjugate_with_no_additional_continuity_assumption unit Z Y φ F rp emb geo af rep land op con (fun z hz=>⟨(all z hz.1 hz.2).1,(all z hz.1 hz.2).2.2⟩)
  intro M u t bounds
  apply the_same_finite_marked_turn_conjugate_cluster_persists_under_every_bounded_radial_and_fractional_turn_displacement_if_the_heights_on_that_subsequence_vanish h (φ∘Y) ch cv kn kp _ j inc _ null cluster u t bounds
  · intro z zx zy
    have f:=all z zx zy
    obtain ⟨dv,bound⟩:=rough z ⟨zx,zy⟩
    exact ⟨f.2.1,f.2.2.1.differentiableAt (by simp),dv,fun d=>⟨f.2.2.2 d,bound d⟩⟩
  · filter_upwards [inc.tendsto_atTop.eventually_gt_atTop 0] with i ip
    let a(t:ℝ):ℂ:=⟨t,k*(j i:ℝ)⟩
    have ca:Continuous a:=by
      have e:a=fun t:ℝ=>(t:ℂ)+((k*(j i:ℝ):ℝ):ℂ)*I:=funext (fun t=>by apply Complex.ext <;> simp [a])
      exact e ▸ Complex.continuous_ofReal.add continuous_const
    have lim:Tendsto (h∘a) (𝓝[>] (0:ℝ)) (𝓝 (h (a 0))):=(ch.comp ca).continuousAt.continuousWithinAt
    apply ge_of_tendsto lim
    filter_upwards [self_mem_nhdsWithin] with t (ht:0<t)
    exact (all (a t) ht (by change 0<k*(j i:ℝ)/k;rw [mul_div_cancel_left₀ _ kn];exact_mod_cast ip)).2.1
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_actual_conjugate_cluster_at_the_marked_circle_of_an_arbitrary_embedded_harmonic_disk_persists_at_all_bounded_radial_and_angular_displacements_on_the_same_return_subsequence
