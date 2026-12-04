import TwoAxisHelicoid.PaperMixedAssociateLocalLimit
import TwoAxisHelicoid.PaperPhysicalAssociateLevelVelocity
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Complex
open scoped Topology

/-- Uniformly mixed projected velocities on a fixed height interval force two
points of each sufficiently late physical curve to have the same projection. -/
theorem mixed_level_velocity_limit_forces_collision {ι : Type*} {l : Filter ι}
    {k : ℝ} (kn : k≠0) (X D : ι→ℝ→ℝ×ℝ)
    (loc : TendstoLocallyUniformly D (fun t => associateLogVelocity k ⟨k*t,t⟩) l)
    (measured : ∀ i t,t∈Icc (-(2*Real.pi)) (2*Real.pi) →
      HasDerivAt (X i) (D i t) t) :
    ∀ᶠ i in l,∃ t∈Ioo (-(2*Real.pi)) (2*Real.pi),
      ∃ u∈Ioo (-(2*Real.pi)) (2*Real.pi),t≠u ∧ X i t=X i u := by
  let T := 2*Real.pi
  let K := Icc (-T) T
  let U := Ioo (-T) T
  let V := fun t : ℝ => associateLogVelocity k ⟨k*t,t⟩
  let C := associatePlanarZero k
  let F := fun i (t : ℝ) => X i t-X i 0+C 0
  have dF (i) (t) (ht : t∈K) : HasDerivAt (F i) (D i t) t :=
    ((measured i t ht).sub_const _).add_const _
  have dC (t) : HasDerivAt C (V t) t := associatePlanarZero_derivative k t
  have unif : TendstoUniformlyOn D V l K := tendstoLocallyUniformly_iff_forall_isCompact.mp loc K isCompact_Icc
  have vF (t : ℝ) (ht : t∈U) : Tendsto (fun i => F i t) l (𝓝 (C t)) := by
    rw [Metric.tendsto_nhds]
    intro ε ep
    let δ := ε/(|t|+1)
    have δp : 0<δ := by dsimp [δ]; positivity
    have zeroMem : (0:ℝ)∈K := by dsimp [K,T]; constructor <;> linarith [Real.pi_pos]
    have htK : t∈K := ⟨ht.1.le,ht.2.le⟩
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp unif δ δp] with i hi
    have bd (y) (hy : y∈K) : ‖D i y-V y‖≤δ := by
      simpa only [← dist_eq_norm,dist_comm (D i y)] using (hi y hy).le
    have est := (convex_Icc (-T) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y hy => ((dF i y hy).sub (dC y)).hasDerivWithinAt) bd zeroMem htK
    have f0 : F i 0=C 0 := by simp [F]
    rw [dist_eq_norm]
    calc
      ‖F i t-C t‖ ≤ δ*|t| := by simpa only [Pi.sub_apply,f0,sub_self,sub_zero,Real.norm_eq_abs] using est
      _ < δ*(|t|+1) := mul_lt_mul_of_pos_left (lt_add_one _) δp
      _ = ε := div_mul_cancel₀ ε (by positivity)
  let J := ContinuousLinearMap.smulRightL ℝ ℝ (ℝ×ℝ) (ContinuousLinearMap.id ℝ ℝ)
  have conv : TendstoLocallyUniformlyOn (fun i => fderiv ℝ (F i)) (fderiv ℝ C) l U := by
    have jloc := J.uniformContinuous.comp_tendstoLocallyUniformlyOn (loc.tendstoLocallyUniformlyOn (s:=U))
    exact (jloc.congr (fun i t ht => (dF i t ⟨ht.1.le,ht.2.le⟩).hasFDerivAt.fderiv.symm)).congr_right
      (fun t _ => (dC t).hasFDerivAt.fderiv.symm)
  have pers := mixed_associate_limit_has_double_points kn F (U:=U) isOpen_Ioo (fun _ h => h)
    (fun i t ht => (dF i t ⟨ht.1.le,ht.2.le⟩).differentiableAt) vF conv
  filter_upwards [pers] with i hi
  obtain ⟨t,ht,u,hu,ne,same⟩ := hi
  exact ⟨t,ht,u,hu,ne,sub_left_injective (add_right_cancel same)⟩

/-- A single embedded Weierstrass end rules out a sequence of mixed local
Gauss profiles. Both the height centers and the real zoom factors may vary. -/
theorem embedded_height_end_excludes_mixed_profiles {ι : Type*} {l : Filter ι} [l.NeBot]
    {k : ℝ} (kn : k≠0) {a : ι→ℝ} (an : ∀ i,a i≠0) (w : ι→ℂ)
    {X : ℂ→Fin 3→ℝ} {U : Set ℂ} (inj : InjOn X U)
    (height : ∀ z∈U,X z 2=z.re) (L : ι→ℝ→ℂ)
    (maps : ∀ i,MapsTo (associateHeightTrack (w i) (a i))
      (Icc (-(2*Real.pi)) (2*Real.pi)) U)
    (data : ∀ i t,t∈Icc (-(2*Real.pi)) (2*Real.pi) →
      HasFDerivAt X (nullRealDerivative (weierstrassTriple (exp (L i t)) 1))
        (associateHeightTrack (w i) (a i) t))
    (loc : TendstoLocallyUniformly (fun i t => associateLogVelocity k (L i t))
      (fun t => associateLogVelocity k ⟨k*t,t⟩) l) : False := by
  let Y := fun i t => associateHorizontalProjection (a i) k (X (associateHeightTrack (w i) (a i) t))
  have coll := mixed_level_velocity_limit_forces_collision kn Y _ loc (fun i t ht =>
    actual_associate_height_track_velocity (w i) _ (an i) k t (data i t ht))
  obtain ⟨i,t,ht,u,hu,ne,eq⟩ := coll.exists
  have one := associate_physical_track_injective (k:=k) (an i) (maps i) inj height
  exact ne (one ⟨ht.1.le,ht.2.le⟩ ⟨hu.1.le,hu.2.le⟩ eq)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.mixed_level_velocity_limit_forces_collision
#print axioms TwoAxisHelicoid.Paper.embedded_height_end_excludes_mixed_profiles
