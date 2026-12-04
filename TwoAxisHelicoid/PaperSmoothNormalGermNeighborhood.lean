import TwoAxisHelicoid.PaperEverySmoothEmbeddedCircleCollar
import TwoAxisHelicoid.PaperOpenNormalCoordinateBand

/-! A finite smooth chart-bump construction of a positive normal thickening
which is jointly C-infinity on a full neighborhood of the central circle. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology
open scoped Topology ContDiff Manifold
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

def spinThickSmoothNeighborhood (F : SpinThickMap Y) : Prop :=
  ∀ t : ℝ,∀ᶠ z in 𝓝 (t:ℂ),ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (spinThickParameter F) z

omit [IsManifold 𝓘(ℂ) ω Y] in
theorem spin_base_thick_smooth_neighborhood (u : RegularSpinCurve Y)
    (su : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter u.map)) : spinThickSmoothNeighborhood (fun p=>u.map p.1) := by
  intro t
  exact Eventually.of_forall fun z=>(su z.re).comp z Complex.reCLM.contDiff.contMDiff.contMDiffAt

theorem spin_bumped_thick_smooth_neighborhood {u : RegularSpinCurve Y} {F : SpinThickMap Y} {a : OrientationCircle→ℝ}
    (old : SpinNormalThickening u F a) (previous : spinThickSmoothNeighborhood F)
    (su : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter u.map))
    (y : Y) (β : SurfaceCircleBump) (sup : tsupport β.value⊆u.map ⁻¹' (chartAt ℂ y).source) :
    spinThickSmoothNeighborhood (spinThickChartBump u F y β) := by
  intro t
  let c := chartAt ℂ y
  let p := fun z : ℂ=>(z.re:OrientationCircle)
  let G := spinThickParameter F
  let H := spinThickParameter (spinThickChartBump u F y β)
  let f := circleRealParameter u.map
  have cp : Continuous p := QuotientAddGroup.continuous_mk.comp Complex.continuous_re
  have core : G (t:ℂ)=u.map (t:OrientationCircle) := by simpa [G,spinThickParameter] using old.center (t:OrientationCircle)
  by_cases m : (t:OrientationCircle)∈tsupport β.value
  · have src : G (t:ℂ)∈c.source := core ▸ sup m
    let B := fun z : ℂ=>c (G z)+(z.im:ℂ)*(β.value (p z):ℂ)*I*spinNormalVelocity u.map c (p z)
    have fsrc : ∀ᶠ z in 𝓝 (t:ℂ),f z.re∈c.source := (u.map.continuous.comp cp).continuousAt (c.open_source.mem_nhds (sup m))
    have gsrc : ∀ᶠ z in 𝓝 (t:ℂ),G z∈c.source := (old.smooth t).continuousAt (c.open_source.mem_nhds src)
    have good (z : ℂ) (cz : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ G z) (fz : f z.re∈c.source) (gz : G z∈c.source) :
        ContDiffAt ℝ ∞ B z := by
      have coord := ((smoothSurfaceChart_at y gz).comp z cz).contDiffAt
      have uc : ContDiffAt ℝ ∞ (c ∘ f) z.re := ((smoothSurfaceChart_at y fz).comp z.re (su z.re)).contDiffAt
      have dc : ContDiffAt ℝ ∞ (deriv (c ∘ f)) z.re := uc.derivWithin (by simp)
      have nv : ContDiffAt ℝ ∞ (fun w : ℂ=>spinNormalVelocity u.map c (p w)) z := dc.comp z Complex.reCLM.contDiff.contDiffAt
      have bw : ContDiffAt ℝ ∞ (fun w : ℂ=>(β.value (p w):ℂ)) z :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp _ (β.smooth.contDiffAt.comp _ Complex.reCLM.contDiff.contDiffAt)
      have im : ContDiffAt ℝ ∞ (fun w : ℂ=>(w.im:ℂ)) z := Complex.ofRealCLM.contDiff.contDiffAt.comp _ Complex.imCLM.contDiff.contDiffAt
      exact coord.add (((im.mul bw).mul contDiffAt_const).mul nv)
    have bt : B (t:ℂ)∈c.target := by simpa [B] using c.map_source src
    have gb : ∀ᶠ z in 𝓝 (t:ℂ),B z∈c.target :=
      (good _ (old.smooth t) (sup m) src).continuousAt (c.open_target.mem_nhds bt)
    have eq : H =ᶠ[𝓝 (t:ℂ)] c.symm ∘ B := gsrc.mono (fun z zm=>by
      change spinThickChartBump u F y β (p z,z.im)=_
      simp only [spinThickChartBump,show F (p z,z.im)∈(chartAt ℂ y).source from zm,↓reduceIte]
      rfl)
    filter_upwards [previous t,fsrc,gsrc,gb,eventually_eventually_nhds.mpr eq] with z oldz fz gz bz ez
    exact (((smoothSurfaceChartInverse_at y bz).comp z (good z oldz fz gz).contMDiffAt) : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (c.symm ∘ B) z).congr_of_eventuallyEq ez
  · have outside : p (t:ℂ)∈(tsupport β.value)ᶜ := m
    have away : ∀ᶠ z in 𝓝 (t:ℂ),p z∉tsupport β.value := cp.continuousAt ((isClosed_tsupport β.value).isOpen_compl.mem_nhds outside)
    have eq : H =ᶠ[𝓝 (t:ℂ)] G := away.mono (fun _ hz=>
      spinThickChartBump_unchanged _ (Or.inr (image_eq_zero_of_notMem_tsupport hz)))
    filter_upwards [previous t,eventually_eventually_nhds.mpr eq] with z smooth eq
    exact smooth.congr_of_eventuallyEq eq

theorem smooth_regular_circle_has_positive_normal_neighborhood (u : RegularSpinCurve Y)
    (su : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter u.map)) :
    ∃ (F : SpinThickMap Y) (a : OrientationCircle→ℝ),SpinNormalThickening u F a ∧ spinThickSmoothNeighborhood F ∧ ∀ q,0<a q := by
  classical
  let y := fun q : OrientationCircle=>u.map q
  have existsB (q : OrientationCircle) : ∃ β : SurfaceCircleBump,β.value q=1 ∧ tsupport β.value⊆u.map ⁻¹' (chartAt ℂ (y q)).source :=
    surfaceCircleBump_within_open ((chartAt ℂ (y q)).open_source.preimage u.map.continuous) q (mem_chart_source ℂ _)
  choose β one supports using existsB
  let U := fun q : OrientationCircle=>{p | 0<(β q).value p}
  have op (q : OrientationCircle) : IsOpen (U q) := isOpen_lt continuous_const (β q).value.continuous
  have cover : (univ:Set OrientationCircle) ⊆ ⋃ q,U q := by
    intro q _
    exact mem_iUnion.mpr ⟨q,show 0<(β q).value q by rw [one];norm_num⟩
  obtain ⟨S,all⟩ := isCompact_univ.elim_finite_subcover U op cover
  have make (T : Finset OrientationCircle) :
      ∃ (F : SpinThickMap Y) (a : OrientationCircle→ℝ),SpinNormalThickening u F a ∧ spinThickSmoothNeighborhood F ∧ (∀ q,0≤a q) ∧
        ∀ i∈T,∀ q∈U i,0<a q := by
    induction T using Finset.induction_on with
    | empty => exact ⟨_,_,spinNormalThickening_start u su,spin_base_thick_smooth_neighborhood u su,fun _=>le_rfl,by simp⟩
    | @insert i T ni ih =>
      obtain ⟨F,a,smooth,near,nonneg,pos⟩ := ih
      refine ⟨_,_,spinThickChartBump_build smooth su (y i) (β i) (supports i),spin_bumped_thick_smooth_neighborhood smooth near su (y i) (β i) (supports i),fun q=>add_nonneg (nonneg _) ((β i).nonneg _),?_⟩
      intro j hj q hq
      rcases Finset.mem_insert.mp hj with rfl|jT
      · exact add_pos_of_nonneg_of_pos (nonneg _) hq
      · exact add_pos_of_pos_of_nonneg (pos j jT q hq) ((β i).nonneg _)
  obtain ⟨F,a,h,near,_,pos⟩ := make S
  refine ⟨F,a,h,near,fun q=>?_⟩
  obtain ⟨i,mi,m⟩ := mem_iUnion₂.mp (all (mem_univ q))
  exact pos i mi q m

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.smooth_regular_circle_has_positive_normal_neighborhood
