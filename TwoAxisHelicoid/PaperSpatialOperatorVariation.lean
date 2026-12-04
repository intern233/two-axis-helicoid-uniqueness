import TwoAxisHelicoid.PaperSpatialTangentEquation
import Mathlib.Analysis.Calculus.ContDiff.Bounds

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology
open scoped ContDiff Topology

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def spatialOperatorFamily (F : ℝ × P → E) (q : ℝ × P) : E × (P →L[ℝ] E) :=
  (F q,(fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ ℝ P))

def spatialOperatorField (V : E → E) (q : E × (P →L[ℝ] E)) : E × (P →L[ℝ] E) :=
  (V q.1,(fderiv ℝ V q.1).comp q.2)

theorem spatialOperatorFamily_smoothAt (F : ℝ × P → E) {q : ℝ × P}
    (sm : ContDiffAt ℝ ∞ F q) : ContDiffAt ℝ ∞ (spatialOperatorFamily F) q :=
  sm.prodMk ((sm.fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const)

theorem spatialOperatorField_smoothAt (V : E → E) {q : E × (P →L[ℝ] E)}
    (sm : ContDiffAt ℝ ∞ V q.1) : ContDiffAt ℝ ∞ (spatialOperatorField V) q :=
  (sm.comp q contDiffAt_fst).prodMk (((sm.fderiv_right (m := ∞) (by simp)).comp q contDiffAt_fst).clm_comp contDiffAt_snd)

private theorem project_fderiv {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {U : ℝ × P → H} {q : ℝ × P} (su : DifferentiableAt ℝ U q)
    (e : ℝ × P) (L : H →L[ℝ] G) : fderiv ℝ (L ∘ U) q e = L (fderiv ℝ U q e) :=
  DFunLike.congr_fun (L.hasFDerivAt.comp q su.hasFDerivAt).fderiv e

theorem spatialOperatorFamily_satisfies_ode (F : ℝ × P → E) (V : E → E)
    {q : ℝ × P} (sm : ContDiffAt ℝ ∞ F q) (dv : DifferentiableAt ℝ V (F q))
    (ode : ∀ᶠ y in 𝓝 q, fderiv ℝ F y (1,0) = V (F y)) :
    fderiv ℝ (spatialOperatorFamily F) q (1,0) =
      spatialOperatorField V (spatialOperatorFamily F q) := by
  let U := spatialOperatorFamily F
  let e : ℝ × P := (1,0)
  have su : DifferentiableAt ℝ U q := (spatialOperatorFamily_smoothAt F sm).differentiableAt (by simp)
  apply Prod.ext
  · exact (project_fderiv su e (ContinuousLinearMap.fst ℝ E _)).symm.trans ode.self_of_nhds
  · apply ContinuousLinearMap.ext
    intro v
    let L := (ContinuousLinearMap.id ℝ E).prodMap (ContinuousLinearMap.apply ℝ E v)
    have eq := (project_fderiv su e L).symm.trans (spatialTangentFamily_satisfies_ode F V sm dv ode v)
    exact congrArg Prod.snd eq

theorem spatialOperatorFamily_slice (F : ℝ × P → E) {t : ℝ} {x : P}
    (ds : DifferentiableAt ℝ F (t,x)) :
    (spatialOperatorFamily F (t,x)).2 = fderiv ℝ (fun y => F (t,y)) x := by
  have h : HasFDerivAt (fun y : P => (t,y)) (ContinuousLinearMap.inr ℝ ℝ P) x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  exact (ds.hasFDerivAt.comp x h).fderiv.symm

/-- Growth of the entire spatial first derivative along a fixed parameter
orbit. At each time, a different smooth extension of the physical spray
may describe the ODE in a neighborhood of that orbit point. -/
theorem spatial_fderiv_bound_along_orbit (F : ℝ × P → E) {x : P} {a b K D : ℝ}
    (sm : ∀ t∈Icc a b, ContDiffAt ℝ ∞ F (t,x))
    (fields : ∀ t∈Ico a b, ∃ V : E → E, DifferentiableAt ℝ V (F (t,x)) ∧
      ‖fderiv ℝ V (F (t,x))‖ ≤ K ∧ ∀ᶠ y in 𝓝 (t,x), fderiv ℝ F y (1,0) = V (F y))
    (start : ‖(spatialOperatorFamily F (a,x)).2‖ ≤ D) :
    ∀ t∈Icc a b, ‖(spatialOperatorFamily F (t,x)).2‖ ≤ gronwallBound D K 0 (t-a) := by
  let U := spatialOperatorFamily F
  let A := fun t => (U (t,x)).2
  have time (t : ℝ) (ht : t∈Icc a b) : HasDerivAt A (fderiv ℝ U (t,x) (1,0)).2 t := by
    have lin : HasDerivAt (fun s : ℝ => (s,x)) (1,0) t := (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    have du : HasFDerivAt U (fderiv ℝ U (t,x)) (t,x) :=
      ((spatialOperatorFamily_smoothAt F (sm t ht)).differentiableAt (by simp)).hasFDerivAt
    exact (ContinuousLinearMap.snd ℝ E (P →L[ℝ] E)).hasFDerivAt.comp_hasDerivAt t (du.comp_hasDerivAt t lin)
  apply norm_le_gronwallBound_of_norm_deriv_right_le
    (fun t ht => (time t ht).continuousAt.continuousWithinAt)
    (fun t ht => (time t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt) start
  intro t ht
  obtain ⟨V,dv,bv,ode⟩ := fields t ht
  have eq := congrArg Prod.snd (spatialOperatorFamily_satisfies_ode F V (sm t ⟨ht.1,ht.2.le⟩) dv ode)
  dsimp only [A,U]
  rw [eq,add_zero]
  exact ((fderiv ℝ V _).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_right bv (norm_nonneg _))

#print axioms spatialOperatorFamily_satisfies_ode
#print axioms spatial_fderiv_bound_along_orbit
end TwoAxisHelicoid.Paper
