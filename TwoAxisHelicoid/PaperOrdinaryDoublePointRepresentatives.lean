import TwoAxisHelicoid.PaperSurfaceNoTripleBump
import TwoAxisHelicoid.PaperEverySurfaceFiniteTransverseCurves

/-! Every actual mod-two singular homology class has a smooth regular representative
with only finitely many ordinary transverse double points on an arbitrary Riemann surface. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 2200000
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

theorem selfTransverse_regular_circle_homotopic_without_triples (u : RegularSpinCurve Y)
    (hu : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter u.map)) (tr : surfaceCurveSelfTransverse u.map) :
    ∃ w : RegularSpinCurve Y,ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter w.map) ∧
      ContinuousMap.Homotopic u.map w.map ∧ surfaceCurveSelfTransverse w.map ∧ ∀ a b c, spinNoTripleAt w.map a b c := by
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
        ContinuousMap.Homotopic u.map w.map ∧ safe w.map ∧ surfaceCurveSelfTransverse w.map ∧
        ∀ a b d,(∃ p∈T,a∈O p) → spinNoTripleAt w.map a b d := by
    induction T using Finset.induction_on with
    | empty =>
      exact ⟨u,hu,ContinuousMap.Homotopic.refl _,fun p _=>supports p,tr,by simp⟩
    | @insert j T hj ih =>
      have hjS : j∈S := incl (Finset.mem_insert_self ..)
      obtain ⟨v,sv,hv,valid,vtr,good⟩ := ih (Finset.Subset.trans (Finset.subset_insert _ _) incl)
      have supj : tsupport (β j).charge⊆v.map ⁻¹' (c j).source := by rw [(β j).charge_tsupport];exact valid j hjS
      let allow := fun z : ℂ × ℂ=>∀ p∈S,MapsTo (surfaceDoubleCharged (c j) v.map (β j).charge z) (tsupport (β p).value) (c p).source
      have allowed : ∀ᶠ z in 𝓝 (0:ℂ × ℂ),allow z :=
        (eventually_all_finset S).mpr (fun p hp=>surfaceDoubleCharged_preserves_compact supj
          (isClosed_tsupport (β p).value).isCompact (c p).open_source (valid p hp))
      obtain ⟨z,w,ok,sw,hom,eq,wtr,step⟩ := surface_double_bump_regular_general_position (x j) (β j) v sv vtr (valid j hjS) allow allowed
      refine ⟨w,sw,hv.trans hom,?_,wtr,?_⟩
      · intro p hp t ht
        rw [eq]
        exact ok p hp ht
      · rintro a b d ⟨p,hp,mem⟩
        apply step a b d
        rcases Finset.mem_insert.mp hp with rfl|old
        · exact Or.inr (Or.inl mem)
        · exact Or.inl (good _ _ _ ⟨p,old,mem⟩)
  obtain ⟨w,sw,hom,_,wtr,resolved⟩ := build S (by rfl)
  refine ⟨w,sw,hom,wtr,?_⟩
  intro a b d
  apply resolved a b d
  simpa only [mem_iUnion,exists_prop] using cover (mem_univ a)

/-- Every multiple image has EXACTLY two preimages. All transversality, finiteness,
and absence-of-triple assertions concern the same geometric representative. -/
theorem surfaceSingularH1_ordinary_double_point_representative [PathConnectedSpace Y]
    (c : geometricSingularH1 Y) :
    ∃ w : RegularSpinCurve Y,ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter w.map) ∧
      geometricCircleHomologyClass w.map=c ∧ surfaceCurveSelfTransverse w.map ∧ (spinCurveMultipleImage w.map).Finite ∧
      ∀ p∈spinCurveMultipleImage w.map,∃ a b : OrientationCircle,a≠b ∧ w.map a=p ∧ w.map b=p ∧
        ∀ q,w.map q=p → q=a ∨ q=b := by
  obtain ⟨u,hu,cls,tr,_⟩ := surfaceSingularH1_selfTransverse_finite_representative c
  obtain ⟨w,hw,hom,wtr,no⟩ := selfTransverse_regular_circle_homotopic_without_triples u hu tr
  refine ⟨w,hw,(geometricCircleHomologyClass_of_free_homotopy hom).symm.trans cls,wtr,
    multipleImage_finite_of_circle_double_pairs w.map (selfTransverse_regular_circle_has_finite_double_pairs w hw wtr),?_⟩
  rintro p ⟨a,b,ab,ea,eb⟩
  refine ⟨a,b,ab,ea,eb,?_⟩
  intro q eq
  by_cases qa : q=a
  · exact Or.inl qa
  by_cases qb : q=b
  · exact Or.inr qb
  exact (no a b q ab (Ne.symm qa) (Ne.symm qb) (ea.trans eb.symm) (ea.trans eq.symm)).elim

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.surfaceSingularH1_ordinary_double_point_representative
