import TwoAxisHelicoid.PaperLocalizedPhysicalEnergyDivergesOnEveryAngularWindowWithConfinedRadialContacts
import TwoAxisHelicoid.PaperActualAngularAreaInIdealParameter
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function Metric MeasureTheory
open scoped Topology Manifold ContDiff ENNReal ComplexOrder RealInnerProductSpace

/-- Convert exact radial penetrations of an original conformal chart into divergent
rescaled Riemannian area in a prescribed translated ball, with material labels retained. -/
theorem actual_translated_ball_has_divergent_marked_area_from_uniform_radial_penetration
    (s:PaperSurface){M:Set E3}(hs:s.image=M)(j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3}(normal:IsGeometricUnitNormalField M N){S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (e:OpenPartialHomeomorph M ℂ)(he:letI:=S;e∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    {A α β b:ℝ}(ap:0<A)(ab:α<β)(bp:0<b)(z:E3)(a:ℕ→ℝ)(pos:∀i,0<a i)(l:Filter ℕ)
    (sub:((Ioo 0 A) ×ℂ (Icc α β))⊆e.target)
    (esc:∀i,∃h>0,∀x:ℝ,0<x→x<h→∀y∈Icc α β,b≤‖a i • (e.symm ⟨x,y⟩:E3)-z‖)
    (hit:∀δ>0,∀ᶠ i in l,∀y∈Icc α β,∃x∈Ioo (0:ℝ) δ,‖a i • (e.symm ⟨x,y⟩:E3)-z‖≤b/4):
    let U:=((Ioo 0 A) ×ℂ (Icc α β))
    Tendsto (fun i=>s.rescaledAreaFrom {q:s.carrier|j q∈e.source ∧ e (j q)∈U} a i (ball z b)) l (𝓝 ⊤):=by
  intro U
  let _:=S
  obtain ⟨_,_,_,sm,_,_,_⟩:=raw_dirichlet_parameter s hs j jp normal hS e he
  let X(i:ℕ):ℂ→E3:=fun w=>a i • (e.symm w:E3)
  have smooth(i:ℕ):ContDiffOn ℝ ∞ (X i) e.target:=sm.const_smul (a i)
  let D(i:ℕ)(w:ℂ):E3:=fderiv ℝ (X i) w 1
  have cX(i:ℕ):ContinuousOn (fun w=>X i w-z) U:=((smooth i).continuousOn.sub continuousOn_const).mono sub
  have cD(i:ℕ):ContinuousOn (D i) U:=((smooth i).continuousOn_fderiv_of_isOpen e.open_target (by simp)).clm_apply continuousOn_const |>.mono sub
  have mD(i:ℕ):Measurable (D i):=measurable_fderiv_apply_const ℝ (X i) (1:ℂ)
  have der(i:ℕ)(y:ℝ)(hy:y∈Icc α β)(x:ℝ)(hx:x∈Ioo (0:ℝ) A):
      HasDerivAt (fun t:ℝ=>X i ⟨t,y⟩-z) (D i ⟨x,y⟩) x:=by
    have qt:=sub (show (⟨x,y⟩:ℂ)∈U from ⟨hx,hy⟩)
    have dx:=((smooth i).contDiffAt (e.open_target.mem_nhds qt)).differentiableAt (by simp)
    have lift:HasDerivAt (fun w:ℝ=>(⟨w,y⟩:ℂ)) (1:ℂ) x:=by
      have eq:(fun w:ℝ=>(⟨w,y⟩:ℂ))=fun w:ℝ=>(w:ℂ)+(y:ℂ)*I:=by funext w;exact (Complex.re_add_im ⟨w,y⟩).symm
      rw [eq]
      exact (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x:=x)).add_const _
    exact (dx.hasFDerivAt.comp_hasDerivAt x lift).sub_const z
  have mass:=localized_physical_shell_energy_diverges_from_confined_radial_contacts l (fun i w=>X i w-z) D ap ab
    (show b/4<b/2 by linarith) cX cD mD der (fun i=>by
      obtain ⟨h,hp,far⟩:=esc i;exact ⟨h,hp,fun x xp xh y hy=>(show b/2≤b by linarith).trans (far x xp xh y hy)⟩) hit
  have mU:MeasurableSet U:=Complex.measurableEquivRealProd.measurable (measurableSet_Ioo.prod measurableSet_Icc)
  apply ENNReal.tendsto_nhds_top
  intro n
  filter_upwards [mass (n:ℝ)] with i bound
  rw [actual_marked_rescaled_area_eq_ideal_parameter_energy s hs j jp normal hS e he a i (pos i) mU measurableSet_ball]
  have incl:{w∈U|‖X i w-z‖∈Icc (b/4) (b/2)}⊆{w:ℂ|(w∈e.target ∧ w∈U) ∧ X i w∈ball z b}:=by
    rintro w ⟨wu,_,high⟩
    exact ⟨⟨sub wu,wu⟩,by rw [mem_ball,dist_eq_norm];exact high.trans_lt (half_lt_self bp)⟩
  simpa only [ENNReal.ofReal_natCast] using bound.trans_le (lintegral_mono_set incl)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_translated_ball_has_divergent_marked_area_from_uniform_radial_penetration
