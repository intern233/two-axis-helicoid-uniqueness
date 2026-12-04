import TwoAxisHelicoid.PaperZeroDoubleChargeTangents
import TwoAxisHelicoid.PaperChargedTripleObstruction

/-! Remove all triples touched by one pulse while keeping an arbitrary
previously self-transverse compact surface curve self-transverse. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 2000000
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

theorem surface_double_bump_regular_general_position (y : Y) (β : SurfaceCircleBump) (u : RegularSpinCurve Y)
    (hu : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter u.map)) (oldTr : surfaceCurveSelfTransverse u.map)
    (supp : tsupport β.value⊆u.map ⁻¹' (chartAt ℂ y).source)
    (allow : ℂ × ℂ → Prop) (allowed : ∀ᶠ z in 𝓝 (0:ℂ × ℂ),allow z) :
    ∃ (z : ℂ × ℂ) (w : RegularSpinCurve Y), allow z ∧
      ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter w.map) ∧ ContinuousMap.Homotopic u.map w.map ∧
      (∀ q,w.map q=surfaceDoubleCharged (chartAt ℂ y) u.map β.charge z q) ∧
      surfaceCurveSelfTransverse w.map ∧ ∀ a b d,
        spinNoTripleAt u.map a b d ∨ β.value a≠0 ∨ β.value b≠0 ∨ β.value d≠0 → spinNoTripleAt w.map a b d := by
  let f := circleRealParameter u.map
  let c := chartAt ℂ y
  let θ := circleRealParameter β.charge
  let H := f ⁻¹' c.source
  let Q := c '' spinCurveMultipleImage u.map
  have finiteQ : Q.Finite := (multipleImage_finite_of_circle_double_pairs u.map
    (selfTransverse_regular_circle_has_finite_double_pairs u hu oldTr)).image _
  have supQ : tsupport β.charge⊆u.map ⁻¹' c.source := β.charge_tsupport ▸ supp
  have choose := allowed.and ((surfaceDoubleCharged_eventually_stays (isClosed_tsupport β.charge).isCompact supQ).and
    (surfaceDoubleCharged_regular_homotopic_circles y u hu β.charge β.charge_smooth supQ))
  obtain ⟨ε,ep,per⟩ := Metric.mem_nhds_iff.mp choose
  have ds (t : ℝ) (m : t∈H) : DifferentiableAt ℝ (c ∘ f) t :=
    (((smoothSurfaceChart_at y m).comp t (hu t)).contDiffAt.differentiableAt (by simp))
  have dt (t : ℝ) (_ : t∈H) := β.charge_smooth.differentiable (by simp) t
  obtain ⟨z,hz,avoid,triple,pairs⟩ := small_double_charge_in_general_position
    (c ∘ f) θ H ds dt Q finiteQ.countable ε ep
  obtain ⟨ad,keep,w,hw,wmap,hom⟩ := per (by simpa only [mem_ball,dist_zero_right] using hz)
  refine ⟨z,w,ad,hw,hom,wmap,?_,?_⟩
  all_goals
    let v := circleRealParameter w.map
    let F := doubleChargedPlaneCurve (c ∘ f) θ z
    have membership (t : ℝ) : v t∈c.source ↔ f t∈c.source := by
      change w.map (t:OrientationCircle)∈c.source ↔ _
      rw [wmap]
      exact surfaceDoubleCharged_source_iff keep _
    have cv (t : ℝ) (m : t∈H) : c (v t)=F t := by
      change c (w.map (t:OrientationCircle))=_
      rw [wmap]
      exact surfaceDoubleCharged_coordinates keep m
    have mem (t : ℝ) (hn : β.value (t:OrientationCircle)≠0) : t∈H :=
      supp (subset_closure (show (t:OrientationCircle)∈Function.support β.value from hn))
    have nz (t : OrientationCircle) : β.charge t ≠ 0 ↔ β.value t ≠ 0 := by rw [←β.charge_norm,norm_ne_zero_iff]
  · have derivV (t : ℝ) (m : t∈H) : deriv (c ∘ v) t=deriv F t := by
      have near : ∀ᶠ s in 𝓝 t,f s∈c.source := f.continuous.continuousAt (c.open_source.mem_nhds m)
      exact (show c ∘ v=ᶠ[𝓝 t] F from near.mono (fun s hs=>cv s hs)).deriv_eq
    intro a b diff same
    change v a=v b at same
    by_cases hit : β.value (a:OrientationCircle)≠0 ∨ β.value (b:OrientationCircle)≠0
    · have both : a∈H ∧ b∈H := by
        rcases hit with h|h
        · have h₁ := (membership a).mpr (mem _ h)
          exact ⟨mem _ h,(membership b).mp (same ▸ h₁)⟩
        · have h₂ := (membership b).mpr (mem _ h)
          exact ⟨(membership a).mp (same.symm ▸ h₂),mem _ h⟩
      have p := pairs a both.1 b both.2 (β.charge_distinguishes diff hit) ((cv a both.1).symm.trans ((congrArg c same).trans (cv b both.2)))
      let rg (t : ℝ) : SmoothRegularSurfaceGerm v t := ⟨hw t,w.regular t⟩
      apply (two_surface_germs_transverse_in_fixed_chart_iff (rg a) (rg b) same y ((membership a).mpr both.1)).mp
      rw [derivV a both.1,derivV b both.2]
      exact p
    · obtain ⟨za,zb⟩ := not_or.mp hit
      obtain ⟨pa,da⟩ := doubleCharged_preserves_regular_velocity_at_charge_zero y β u w hu hw supQ z keep wmap a (not_not.mp za)
      obtain ⟨pb,db⟩ := doubleCharged_preserves_regular_velocity_at_charge_zero y β u w hu hw supQ z keep wmap b (not_not.mp zb)
      change v a=f a at pa
      change v b=f b at pb
      have old := pa.symm.trans (same.trans pb)
      have orig := oldTr a b diff old
      change crossingDeterminant (deriv (chartAt ℂ (v a) ∘ v) a) (deriv (chartAt ℂ (v a) ∘ v) b)≠0
      change deriv (chartAt ℂ (v b) ∘ v) b=deriv (chartAt ℂ (f b) ∘ f) b at db
      rw [←same,←old] at db
      rw [da,db]
      exact orig
  · have stable (t : OrientationCircle) (zero : β.charge t=0) : w.map t=u.map t :=
      (wmap t).trans (surfaceChartBumped_at_zero_value _ zero)
    have sep (a b : OrientationCircle) (diff : a≠b) (active : β.charge a≠0 ∨ β.charge b≠0) : β.charge a ≠ β.charge b :=
      β.charge_distinguishes diff (active.imp (nz a).mp (nz b).mp)
    have avoids (t : OrientationCircle) (active : β.charge t≠0) : w.map t∉spinCurveMultipleImage u.map := by
      obtain ⟨a,rfl⟩ := QuotientAddGroup.mk_surjective t
      have ma := mem a ((nz _).mp active)
      intro old
      apply avoid a ma active
      rw [←show c (w.map (a:OrientationCircle))=doubleChargedPlaneCurve (c ∘ f) θ z a from cv a ma]
      exact ⟨_,old,rfl⟩
    have generic (a b d : OrientationCircle) (ab : β.charge a≠β.charge b) (ad : β.charge a≠β.charge d) (bd : β.charge b≠β.charge d)
        (eq : w.map a=w.map b) (eq' : w.map a=w.map d) : False := by
      obtain ⟨a,rfl⟩ := QuotientAddGroup.mk_surjective a
      obtain ⟨b,rfl⟩ := QuotientAddGroup.mk_surjective b
      obtain ⟨d,rfl⟩ := QuotientAddGroup.mk_surjective d
      have ma : a∈H := by
        by_cases hit : β.charge (a:OrientationCircle)≠0
        · exact mem a ((nz _).mp hit)
        · have hb : β.charge (b:OrientationCircle)≠0 := fun v0=>ab ((not_not.mp hit).trans v0.symm)
          have m := (membership b).mpr (mem b ((nz _).mp hb))
          exact (membership a).mp (eq.symm ▸ m)
      have va := (membership a).mpr ma
      have mb := (membership b).mp (eq ▸ va)
      have md := (membership d).mp (eq' ▸ va)
      exact triple a ma b mb d md ab ad bd ((cv a ma).symm.trans ((congrArg c eq).trans (cv b mb)))
        ((cv a ma).symm.trans ((congrArg c eq').trans (cv d md)))
    intro a b d ok
    apply double_charge_no_triple (⇑u.map) (⇑w.map) (⇑β.charge) stable sep avoids generic a b d
    simpa only [nz] using ok

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.surface_double_bump_regular_general_position
