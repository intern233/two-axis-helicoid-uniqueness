import TwoAxisHelicoid.PaperPhysicalCriticalTiltParameters

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Function Set Matrix Topology Metric
open scoped Topology ContDiff Manifold

/-- Differentiability of the actual map of exceptional slope-level pairs.
The source is only three-dimensional, including the free normal component. -/
theorem physicalCriticalTilt_differentiableAt {Y:ℂ→Fin 3→ℝ} {f:ℂ→ℝ} {p:ℂ×ℝ}
    (ay:AnalyticAt ℝ Y p.1) (con:ConformalCoordinateDerivatives Y p.1)
    (inj:Injective (fderiv ℝ Y p.1)) (sf:ContDiffAt ℝ 2 f p.1) :
    DifferentiableAt ℝ (physicalCriticalTilt (Y:=Y) f) p := by
  let A:=planePartial 1 Y
  let B:=planePartial I Y
  let n:=harmonicChartNormal Y
  let g:=fun z=>A z ⬝ᵥ A z
  have aa:AnalyticAt ℝ A p.1:=planePartial_analyticAt ay 1
  have ab:AnalyticAt ℝ B p.1:=planePartial_analyticAt ay I
  have ag:AnalyticAt ℝ g p.1:=(spatialDotBilinear.analyticAt_bilinear (A p.1,A p.1)).comp (f:=fun z=>(A z,A z)) (aa.prod aa)
  obtain ⟨an,gp,_⟩:=harmonicChartNormal_data ay con inj
  have part(e:ℂ):DifferentiableAt ℝ (planePartial e f) p.1:=
    ((sf.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero
  let V:=fun q:ℂ×ℝ=>(-planePartial 1 f q.1/g q.1) • A q.1 +
    (-planePartial I f q.1/g q.1) • B q.1 + q.2 • n q.1
  have coeff(e:ℂ):DifferentiableAt ℝ (fun q:ℂ×ℝ=> -planePartial e f q.1/g q.1) p:=by
    have nn:g p.1≠0:=gp.ne'
    have dc:DifferentiableAt ℝ (fun z:ℂ=> -planePartial e f z/g z) p.1:=by
      simp only [div_eq_mul_inv]
      exact (part e).neg.mul (ag.inv nn).differentiableAt
    exact dc.comp p differentiableAt_fst
  have dv:DifferentiableAt ℝ V p:=
    (((coeff 1).smul (aa.differentiableAt.comp p differentiableAt_fst)).add
     ((coeff I).smul (ab.differentiableAt.comp p differentiableAt_fst))).add
     (differentiableAt_snd.smul (an.differentiableAt.comp p differentiableAt_fst))
  have f0:= (sf.differentiableAt two_ne_zero).comp p differentiableAt_fst
  have dy:=ay.differentiableAt.comp p differentiableAt_fst
  have pairing:DifferentiableAt ℝ (fun z:ℂ×ℝ=>V z ⬝ᵥ Y z.1) p:=
    (spatialDotBilinear.analyticAt_bilinear (V p,Y p.1)).differentiableAt.comp (f:=fun z:ℂ×ℝ=>(V z,Y z.1)) p (dv.prodMk dy)
  exact dv.prodMk (f0.add pairing)

/-- On any countable physical chart cover, slope-level pairs which are
simultaneously regular for all charts form a dense set in parameter space. -/
theorem dense_slopes_and_levels_regular_in_physical_charts {ι:Type*} [Countable ι]
    (Y:ι→ℂ→Fin 3→ℝ) (f:ι→ℂ→ℝ) (D:ι→Set ℂ)
    (geom:∀ i z,z∈D i→AnalyticAt ℝ (Y i) z ∧ ConformalCoordinateDerivatives (Y i) z ∧
      Injective (fderiv ℝ (Y i) z) ∧ ContDiffAt ℝ 2 (f i) z) :
    Dense {v:(Fin 3→ℝ)×ℝ|∀ i z,z∈D i→f i z+v.1 ⬝ᵥ Y i z=v.2 →
      ∃ e:ℂ,planePartial e (f i) z+v.1 ⬝ᵥ planePartial e (Y i) z≠0} := by
  classical
  let E:=fun i=>D i ×ˢ (univ:Set ℝ)
  have dense:=dense_regular_tilt_of_chart_parameters (fun i=>physicalCriticalTilt (Y:=Y i) (f i)) E
    (fun i p hp=>by
      obtain ⟨a,c,j,h⟩:=geom i p.1 hp.1
      exact (physicalCriticalTilt_differentiableAt a c j h).differentiableWithinAt)
  apply dense.mono
  rintro ⟨v,b⟩ notbad i z hz level
  by_contra! crit
  obtain ⟨ay,c,j,_⟩:=geom i z hz
  obtain ⟨t,hit⟩:=physical_critical_tilt_parametrizes ay c j v crit
  apply notbad
  apply mem_iUnion.mpr
  exact ⟨i,⟨(z,t),⟨hz,mem_univ _⟩,hit.trans (congrArg (Prod.mk v) level)⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.dense_slopes_and_levels_regular_in_physical_charts
