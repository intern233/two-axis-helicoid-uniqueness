import TwoAxisHelicoid.TwoFamilyMinimalContact
import TwoAxisHelicoid.PaperGeometricInducedAtlas
import TwoAxisHelicoid.PaperInducedAtlasHarmonic
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace
open scoped Topology Manifold ContDiff
noncomputable section

/-- If one compact portion and a translate of itself first meet in
interior points, their germs coincide at the displacement of contact. -/
theorem raw_compact_farthest_translate_contact {M : Set E3}
    (hM : IsEmbeddedMinimalPuncturedTorus M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {K : Set M} {p q:M} (pin:p∈interior K) (qin:q∈interior K)
    (v : Fin 3→ℝ) (t:ℝ) (meet:WithLp.ofLp (p:E3)+t • v=WithLp.ofLp (q:E3))
    (sep : ∀ s:ℝ,t<s → ∀ x∈K,∀ y∈K,WithLp.ofLp (x:E3)+s • v≠WithLp.ofLp (y:E3)) :
    ∀ᶠ x : M in 𝓝 p, ∃ y∈K,WithLp.ofLp (x:E3)+t • v=WithLp.ofLp (y:E3) := by
  obtain ⟨S,hS⟩:=geometric_unit_normal_has_induced_atlas hM normal
  let _:=S
  let _:=hS.1
  let e:=chartAt ℂ p
  let d:=chartAt ℂ q
  let W:=fun x:M => WithLp.ofLp (x:E3)
  let X:= W ∘ e.symm
  let Y:= W ∘ d.symm
  let a:=e p
  let b:=d q
  have ep : p∈e.source:=mem_chart_source _ _
  have dq : q∈d.source:=mem_chart_source _ _
  have src : X a=W p := congrArg W (e.left_inv ep)
  have tar : Y b=W q := congrArg W (d.left_inv dq)
  have atlas:=paper_induced_atlas_harmonic hM hS normal.continuous normal.unit
  have xdata:=atlas e (chart_mem_atlas ℂ p)
  have ydata:=atlas d (chart_mem_atlas ℂ q)
  have ha (u:ℂ) (inside:u∈e.target) : (∀ i, HarmonicAt (fun w => X w i) u) ∧
      ConformalCoordinateDerivatives X u :=
    ⟨fun i => (xdata.2 u inside).1.comp_CLM (ContinuousLinearMap.proj i),(xdata.2 u inside).2⟩
  have hb (u:ℂ) (inside:u∈d.target) : (∀ i, HarmonicAt (fun w => Y w i) u) ∧
      ConformalCoordinateDerivatives Y u :=
    ⟨fun i => (ydata.2 u inside).1.comp_CLM (ContinuousLinearMap.proj i),(ydata.2 u inside).2⟩
  have ta:=e.map_source ep
  have tb:=d.map_source dq
  have ax : AnalyticAt ℝ X a := analyticAt_pi_iff.mpr fun i => _root_.HarmonicAt.analyticAt ((ha a ta).1 i)
  have ay : AnalyticAt ℝ Y b := analyticAt_pi_iff.mpr fun i => _root_.HarmonicAt.analyticAt ((hb b tb).1 i)
  let F := fun (u : ℝ × ℂ) => X u.2+u.1 • v
  let G := fun (u : ℝ × ℂ) => Y u.2
  have af : AnalyticAt ℝ F (t,a) :=
    (ax.comp (g:=X) (f:=fun z:ℝ × ℂ => z.2) (x:=(t,a)) ((ContinuousLinearMap.snd ℝ ℝ ℂ).analyticAt (t,a))).add
      (((ContinuousLinearMap.fst ℝ ℝ ℂ).analyticAt (t,a)).smul analyticAt_const)
  have ag : AnalyticAt ℝ G (t,b) := ay.comp (g:=Y) (f:=fun z:ℝ × ℂ => z.2) (x:=(t,b)) ((ContinuousLinearMap.snd ℝ ℝ ℂ).analyticAt (t,b))
  let U := e.target ∩ e.symm ⁻¹' K
  let V := d.target ∩ d.symm ⁻¹' K
  have un : U∈𝓝 a := inter_mem (e.open_target.mem_nhds ta) (by
    have h : Tendsto e.symm (𝓝 (e p)) (𝓝 (e.symm (e p))) := e.symm.continuousAt ta
    rw [e.left_inv ep] at h
    exact h (mem_interior_iff_mem_nhds.mp pin))
  have vn : V∈𝓝 b := inter_mem (d.open_target.mem_nhds tb) (by
    have h : Tendsto d.symm (𝓝 (d q)) (𝓝 (d.symm (d q))) := d.symm.continuousAt tb
    rw [d.left_inv dq] at h
    exact h (mem_interior_iff_mem_nhds.mp qin))
  have contact := two_minimal_families_first_contact (F:=F) (G:=G) (t:=t) (a:=a) (b:=b)
    (by change X a+t • v=Y b;rw [src,tar];exact meet) af ag (by
      filter_upwards [e.open_target.mem_nhds ta] with z hz
      have hh:=ha z hz
      refine ⟨fun i => ?_,?_⟩
      · change HarmonicAt ((fun u => X u i)+(fun _ => (t • v) i)) z
        exact (hh.1 i).add (harmonicAt_const _)
      · change ConformalCoordinateDerivatives (fun u => X u+t • v) z
        simpa only [ConformalCoordinateDerivatives,Pi.add_apply,fderiv_add_const] using hh.2)
    (by filter_upwards [d.open_target.mem_nhds tb] with z hz;exact hb z hz)
    (by change Injective (fderiv ℝ (fun u => X u+t • v) a);rw [fderiv_add_const];exact (xdata.1 a ta).2)
    (ydata.1 b tb).2 un vn (by
      have frequent : ∃ᶠ s in 𝓝 t, s∈Ioi t := mem_closure_iff_frequently.mp (by rw [closure_Ioi]; exact (show t≤t from le_rfl))
      apply frequent.mono
      intro s st u hu z hz
      exact sep s st _ hu.2 _ hz.2)
  have back:=e.continuousAt ep contact
  filter_upwards [e.open_source.mem_nhds ep,back] with x hx found
  obtain ⟨z,hz,eq⟩:=found
  refine ⟨d.symm z,hz.2,?_⟩
  change Y z=W (e.symm (e x))+t • v at eq
  rw [e.left_inv hx] at eq
  exact eq.symm
end
end TwoAxisHelicoid.Paper
