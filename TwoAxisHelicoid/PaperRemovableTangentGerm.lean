import TwoAxisHelicoid.PaperSingularPointMinimalLeafUniqueness
import TwoAxisHelicoid.EuclideanUnitChartNormal
import Mathlib.Analysis.Normed.Module.FiniteDimension
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Metric Topology Module InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

private theorem derivative_mem_chart_range_iff {X : ℂ → Fin 3 → ℝ} {u : ℂ}
    (inj : Injective (fderiv ℝ X u)) (v : Fin 3 → ℝ) :
    v ∈ (fderiv ℝ X u).range ↔ ⟪coordinateToEuclidean v,euclideanUnitChartNormal X u⟫=0 := by
  let e := (Homeomorph.refl ℂ).toOpenPartialHomeomorph
  have criterion := chartEuclideanTangent_iff_unitNormal (F:=X) (e:=e) inj (coordinateToEuclidean v)
  constructor
  · rintro ⟨t,rfl⟩
    exact criterion.mp ⟨t,rfl⟩
  · intro h
    obtain ⟨t,ht⟩ := criterion.mpr h
    exact ⟨t,surfaceCartesianEquiv.symm.injective ht⟩

/-- Two regular minimal disks agreeing in tangent planes at every punctured
contact have the same surface germ at their common center. -/
theorem minimal_disks_germ_of_punctured_tangent_contacts
    {X Y : ℂ → Fin 3 → ℝ} {u v : ℂ} (meet : X u=Y v)
    (hx : ∀ᶠ z in 𝓝 u,(∀ j,HarmonicAt (fun w => X w j) z) ∧ ConformalCoordinateDerivatives X z)
    (hy : ∀ᶠ z in 𝓝 v,(∀ j,HarmonicAt (fun w => Y w j) z) ∧ ConformalCoordinateDerivatives Y z)
    (ix : Injective (fderiv ℝ X u)) (iy : Injective (fderiv ℝ Y v))
    (contacts : ∀ᶠ z : ℂ × ℂ in 𝓝 (u,v), z ≠ (u,v) → X z.1=Y z.2 →
      (fderiv ℝ X z.1).range=(fderiv ℝ Y z.2).range) :
    (fderiv ℝ X u).range=(fderiv ℝ Y v).range ∧
    (∀ V ∈ 𝓝 v,∀ᶠ z in 𝓝 u,X z ∈ Y '' V) ∧
    (∀ U ∈ 𝓝 u,∀ᶠ z in 𝓝 v,Y z ∈ X '' U) := by
  obtain ⟨U,un,V,vn,contact⟩ := mem_nhds_prod_iff.mp contacts
  have sx : AnalyticAt ℝ X u := analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt (hx.self_of_nhds.1 j)
  have sy : AnalyticAt ℝ Y v := analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt (hy.self_of_nhds.1 j)
  have ni : ∀ᶠ z in 𝓝 u,Injective (fderiv ℝ X z) :=
    (sx.contDiffAt.continuousAt_fderiv (n:=1) one_ne_zero).eventually
      (ContinuousLinearMap.isOpen_injective.mem_nhds ix)
  have same : (fderiv ℝ X u).range=(fderiv ℝ Y v).range := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq _ ((LinearMap.finrank_range_of_inj iy).trans (LinearMap.finrank_range_of_inj ix).symm)
    rintro _ ⟨t,rfl⟩
    rw [derivative_mem_chart_range_iff ix]
    let H := fun p : ℂ × ℂ =>
      ⟪coordinateToEuclidean (fderiv ℝ Y p.2 t),euclideanUnitChartNormal X p.1⟫
    have ch : ContinuousAt H (u,v) := by
      have lhs : ContinuousAt (fun w => coordinateToEuclidean (fderiv ℝ Y w t)) v :=
        coordinateToEuclidean.continuous.continuousAt.comp
          ((sy.contDiffAt.continuousAt_fderiv (n:=1) one_ne_zero).clm_apply continuousAt_const)
      have rhs : ContinuousAt (euclideanUnitChartNormal X) u :=
        (euclideanUnitChartNormal_contDiffAt sx.contDiffAt ix).continuousAt
      exact (lhs.comp (x:=(u,v)) continuous_snd.continuousAt).inner (𝕜:=ℝ)
        (rhs.comp (x:=(u,v)) continuous_fst.continuousAt)
    by_contra ne
    have nonzero : ∀ᶠ p in 𝓝 (u,v),H p≠0 := ch.eventually_ne ne
    obtain ⟨D,dn,E,en,edge⟩ := mem_nhds_prod_iff.mp nonzero
    obtain ⟨b,hb,c,hc,other,equal⟩ := minimal_disk_intersection_has_no_isolated_pair meet hx hy ix iy
      (inter_mem (inter_mem un dn) ni) (inter_mem vn en)
    apply edge (show (b,c) ∈ D ×ˢ E from ⟨hb.1.2,hc.2⟩)
    apply (derivative_mem_chart_range_iff hb.2 _).mp
    rw [contact (show (b,c)∈U ×ˢ V from ⟨hb.1.1,hc.1⟩) other equal]
    exact ⟨t,rfl⟩
  have all (p) (hp:p∈U) (q) (hq:q∈V) (eq:X p=Y q) :
      (fderiv ℝ X p).range=(fderiv ℝ Y q).range := by
    by_cases h:(p,q)=(u,v)
    · rw [show p=u from congrArg Prod.fst h,show q=v from congrArg Prod.snd h]
      exact same
    exact contact (show (p,q)∈U ×ˢ V from ⟨hp,hq⟩) h eq
  refine ⟨same,?_,?_⟩
  · intro W wn
    exact minimal_all_contacts_tangent_germs_coincide hx hy ix iy meet same wn vn
      ((show ∀ᶠ p in 𝓝 u,p∈U from un).mono (fun p hp => all p hp))
  · intro W wn
    apply minimal_all_contacts_tangent_germs_coincide hy hx iy ix meet.symm same.symm wn un
    filter_upwards [vn] with q hq
    exact fun p hp eq => (all p hp q hq eq.symm).symm
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.minimal_disks_germ_of_punctured_tangent_contacts
