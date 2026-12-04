import TwoAxisHelicoid.PaperTrueNormalBumpDerivative

/-! Every smooth regular closed curve in a Riemann surface admits an actual
smooth two-variable extension with a nowhere-zero positive normal derivative. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology
open scoped Topology ContDiff Manifold
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

theorem smooth_regular_circle_has_positive_normal_jet (u : RegularSpinCurve Y)
    (su : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter u.map)) :
    ∃ (F : SpinThickMap Y) (a : OrientationCircle→ℝ),SpinNormalThickening u F a ∧ ∀ q,0<a q := by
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
      ∃ (F : SpinThickMap Y) (a : OrientationCircle→ℝ),SpinNormalThickening u F a ∧ (∀ q,0≤a q) ∧
        ∀ i∈T,∀ q∈U i,0<a q := by
    induction T using Finset.induction_on with
    | empty => exact ⟨_,_,spinNormalThickening_start u su,fun _=>le_rfl,by simp⟩
    | @insert i T ni ih =>
      obtain ⟨F,a,smooth,nonneg,pos⟩ := ih
      refine ⟨_,_,spinThickChartBump_build smooth su (y i) (β i) (supports i),fun q=>add_nonneg (nonneg _) ((β i).nonneg _),?_⟩
      intro j hj q hq
      rcases Finset.mem_insert.mp hj with rfl|jT
      · exact add_pos_of_nonneg_of_pos (nonneg _) hq
      · exact add_pos_of_pos_of_nonneg (pos j jT q hq) ((β i).nonneg _)
  obtain ⟨F,a,h,_,pos⟩ := make S
  refine ⟨F,a,h,fun q=>?_⟩
  obtain ⟨i,mi,m⟩ := mem_iUnion₂.mp (all (mem_univ q))
  exact pos i mi q m

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.smooth_regular_circle_has_positive_normal_jet
