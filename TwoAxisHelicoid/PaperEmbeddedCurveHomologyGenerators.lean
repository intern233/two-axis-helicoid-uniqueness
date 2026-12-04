import TwoAxisHelicoid.PaperEmbeddedPairIntersectionReciprocity
import TwoAxisHelicoid.PaperEveryClassEmbeddedSpinMulticurve

/-! Smooth embedded circles genuinely generate the mod-two singular H1 of a
connected spin surface. The dual character of each such circle vanishes on
its own class. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Bundle CategoryTheory
open scoped Topology ContDiff Manifold BigOperators
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

structure SpinEmbeddedCircle (Y : Type) [TopologicalSpace Y] [ChartedSpace ℂ Y] where
  curve : RegularSpinCurve Y
  smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter curve.map)
  injective : Function.Injective curve.map

def SpinEmbeddedCircle.homology (u : SpinEmbeddedCircle Y) : geometricSingularH1 Y := geometricCircleHomologyClass u.curve.map

def SpinEmbeddedCircle.dual (u : SpinEmbeddedCircle Y) : geometricSingularH1 Y →ₗ[ZMod 2] ZMod 2 :=
  (smoothEmbeddedCurveDual u.curve u.smooth u.injective).hom

theorem SpinEmbeddedCircle.dual_commute (u v : SpinEmbeddedCircle Y) : u.dual v.homology=v.dual u.homology :=
  smooth_embedded_intersection_characters_symmetric u.curve v.curve u.smooth v.smooth u.injective v.injective

omit [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] in
theorem SpinAnnularCollar.self_intersection_zero {u : C(OrientationCircle,Y)} (K : SpinAnnularCollar u) (iu : Function.Injective u) :
    K.singularIntersection (geometricCircleHomologyClass u)=0 := by
  let s : ℝ := 1/2
  have m : s∈Ioo (-1:ℝ) 1 := by dsimp [s];norm_num
  let w := K.parallel s ⟨m.1.le,m.2.le⟩
  have apart (p q : OrientationCircle) : w p≠u q := by
    intro eq
    have eps : (p,s)∈K.chart.source := K.source ⟨mem_univ _,⟨m.1.le,m.2.le⟩⟩
    have zero : (q,(0:ℝ))∈K.chart.source := K.source ⟨mem_univ _,by norm_num⟩
    have same : K.chart (p,s)=K.chart (q,0) := eq.trans (K.center q).symm
    have wrong : s=0 := congrArg Prod.snd (K.chart.injOn eps zero same)
    norm_num [s] at wrong
  have clean : range w ∩ range u=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨⟨p,ep⟩,⟨q,eq⟩⟩
    exact apart p q (ep.trans eq.symm)
  have eval := (K.regular_parallel_intersection u iu s m (by
    rintro t ⟨q,eq⟩
    exact (apart q (t:OrientationCircle) eq).elim)).2
  change ((range w ∩ range u).ncard:ZMod 2)=_ at eval
  simpa only [clean,Set.ncard_empty,Nat.cast_zero] using eval.symm

theorem SpinEmbeddedCircle.dual_self (u : SpinEmbeddedCircle Y) : u.dual u.homology=0 :=
  (smooth_embedded_circle_has_annular_collar u.curve u.smooth u.injective).choose.self_intersection_zero u.injective

def spinEmbeddedCirclesGenerate (Y : Type) [TopologicalSpace Y] [ChartedSpace ℂ Y] : Prop :=
  ∀ x : geometricSingularH1 Y,∃ (J : Type) (_ : Fintype J) (u : J→SpinEmbeddedCircle Y),∑ j,(u j).homology=x

theorem connected_spin_surface_generated_by_embedded_circles [PathConnectedSpace Y]
    (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)) (hμ : IsSurfaceSpinSquare E μ) :
    spinEmbeddedCirclesGenerate Y := by
  intro x
  obtain ⟨J,inst,w,sm,emb,cl⟩ := surfaceSingularH1_embedded_spin_multicurve_representative E μ hμ x
  have inj (j : J) : Function.Injective (w j).map := by
    intro a b e
    have eq : (⟨j,a⟩:SpinFamilyDomain J)=⟨j,b⟩ := emb.injective e
    exact congrArg (fun t : SpinFamilyDomain J=>t.2) eq
  exact ⟨J,inst,fun j=>⟨w j,sm j,inj j⟩,cl⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.connected_spin_surface_generated_by_embedded_circles
