import TwoAxisHelicoid.PaperSelfTransverseDoublePoints
import TwoAxisHelicoid.PaperSurfaceSingleBumpTransversality
import TwoAxisHelicoid.PaperAllGenusRegularRepresentatives

/-! Every singular H₁(Y; ℤ/2) class on an arbitrary connected Riemann surface admits a
smooth regular self-transverse closed curve representative with finitely many double points. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1700000
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

set_option maxHeartbeats 2100000
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

theorem regular_surface_circle_homotopic_selfTransverse (u : RegularSpinCurve Y)
    (hu : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter u.map)) :
    ∃ w : RegularSpinCurve Y,ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter w.map) ∧
      ContinuousMap.Homotopic u.map w.map ∧ surfaceCurveSelfTransverse w.map := by
  classical
  let x := fun p : OrientationCircle=>u.map p
  let c := fun p : OrientationCircle=>chartAt ℂ (x p)
  have pulse (p : OrientationCircle) : ∃ β : SurfaceCircleBump,β.value p=1 ∧ tsupport β.value⊆u.map ⁻¹' (c p).source :=
    surfaceCircleBump_within_open ((c p).open_source.preimage u.map.continuous) p (mem_chart_source ℂ _)
  choose β atCenter supports using pulse
  let O := fun p : OrientationCircle=>{t | (β p).value t≠0}
  have op (p : OrientationCircle) : IsOpen (O p) := isOpen_ne_fun (β p).value.continuous continuous_const
  have all : (univ : Set OrientationCircle)⊆⋃ p,O p := by
    intro p _
    exact mem_iUnion.mpr ⟨p,show (β p).value p≠0 by rw [atCenter];norm_num⟩
  obtain ⟨S,cover⟩ := isCompact_univ.elim_finite_subcover O op all
  let safe := fun (v : C(OrientationCircle,Y))=>∀ p∈S,MapsTo v (tsupport (β p).value) (c p).source
  have build (T : Finset OrientationCircle) (incl : T⊆S) :
      ∃ w : RegularSpinCurve Y,ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter w.map) ∧
        ContinuousMap.Homotopic u.map w.map ∧ safe w.map ∧
        ∀ a b : ℝ,(∃ p∈T,(a:OrientationCircle)∈O p) → surfacePairTransverse w.map a b := by
    induction T using Finset.induction_on with
    | empty =>
      exact ⟨u,hu,ContinuousMap.Homotopic.refl _,fun p _=>supports p,by simp⟩
    | @insert j T hj ih =>
      have hjS : j∈S := incl (Finset.mem_insert_self ..)
      obtain ⟨v,sv,hv,valid,good⟩ := ih (Finset.Subset.trans (Finset.subset_insert _ _) incl)
      have supj : tsupport (β j).charge⊆v.map ⁻¹' (c j).source := by rw [(β j).charge_tsupport];exact valid j hjS
      let allow := fun z : ℂ=>∀ p∈S,MapsTo (surfaceChartBumped (c j) v.map (β j).charge z) (tsupport (β p).value) (c p).source
      have allowed : ∀ᶠ z in 𝓝 (0:ℂ),allow z :=
        (eventually_all_finset S).mpr (fun p hp=>surfaceChartBumped_preserves_compact_in_open supj
          (isClosed_tsupport (β p).value).isCompact (c p).open_source (valid p hp))
      obtain ⟨z,w,ok,sw,hom,eq,step⟩ := surface_single_bump_regular_transversality (x j) (β j) v sv (valid j hjS) allow allowed
      refine ⟨w,sw,hv.trans hom,?_,?_⟩
      · intro p hp t ht
        rw [eq]
        exact ok p hp ht
      · rintro a b ⟨p,hp,mem⟩
        apply step a b
        rcases Finset.mem_insert.mp hp with rfl|old
        · exact Or.inr (Or.inl mem)
        · exact Or.inl (good _ _ ⟨p,old,mem⟩)
  obtain ⟨w,sw,hom,_,resolved⟩ := build S (by rfl)
  refine ⟨w,sw,hom,?_⟩
  intro a b
  apply resolved a b
  simpa only [mem_iUnion,exists_prop] using cover (mem_univ (a:OrientationCircle))

theorem geometricCircleHomologyClass_of_free_homotopy {X : Type} [TopologicalSpace X]
    {u v : C(OrientationCircle,X)} (hom : ContinuousMap.Homotopic u v) :
    geometricCircleHomologyClass u=geometricCircleHomologyClass v := by
  obtain ⟨H⟩ := hom
  let k : C(unitInterval × unitInterval,unitInterval × OrientationCircle) :=
    ⟨fun p=>(p.1,(p.2.1:OrientationCircle)),continuous_fst.prodMk (QuotientAddGroup.continuous_mk.comp
      (continuous_subtype_val.comp continuous_snd))⟩
  apply geometricLoopHomologyClass_free_homotopy (geometricOrientationCircleLoop u) (geometricOrientationCircleLoop v) (H.toContinuousMap.comp k)
  · intro t
    exact H.apply_zero _
  · intro t
    exact H.apply_one _
  · intro t
    change H (t,((0:ℝ):OrientationCircle))=H (t,((1:ℝ):OrientationCircle))
    rw [AddCircle.coe_zero,AddCircle.coe_period]

theorem surfaceSingularH1_selfTransverse_finite_representative
    {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [PathConnectedSpace X]
    (c : geometricSingularH1 X) :
    ∃ w : RegularSpinCurve X,ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter w.map) ∧
      geometricCircleHomologyClass w.map=c ∧ surfaceCurveSelfTransverse w.map ∧
      (surfaceCurveDoublePairs w.map).Finite := by
  obtain ⟨u,_,su,eq⟩ := surfaceSingularH1_representedByRegularSmoothClosedCurve
    (Classical.choice (inferInstance : Nonempty X)) c
  obtain ⟨w,sw,hom,tr⟩ := regular_surface_circle_homotopic_selfTransverse u su
  exact ⟨w,sw,(geometricCircleHomologyClass_of_free_homotopy hom).symm.trans eq,tr,selfTransverse_regular_circle_has_finite_double_pairs w sw tr⟩

end TwoAxisHelicoid.Paper
end
