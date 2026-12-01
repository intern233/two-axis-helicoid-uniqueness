import TwoAxisHelicoid.OnePointComplexInversion
import TwoAxisHelicoid.ProperLineCompactification
import TwoAxisHelicoid.OnePointRealCircle
import Mathlib.Topology.Homeomorph.Lemmas

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Topology Function

def onePointFiniteHomeomorph (X : Type*) [TopologicalSpace X] :
    X ≃ₜ {p : OnePoint X // p≠OnePoint.infty} :=
  OnePoint.isOpenEmbedding_coe.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (by
    ext p
    exact OnePoint.ne_infty_iff_exists.symm))

@[simp] theorem onePointFiniteHomeomorph_coe (X : Type*) [TopologicalSpace X] (x : X) :
    ((onePointFiniteHomeomorph X x).1 : OnePoint X)=x := rfl

def onePointHomeomorphFinitePart {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (H : OnePoint X ≃ₜ OnePoint Y) (infinity : H OnePoint.infty=OnePoint.infty) : X ≃ₜ Y :=
  (onePointFiniteHomeomorph X).trans ((H.subtype (fun p => by
    rw [← infinity,H.injective.ne_iff])).trans (onePointFiniteHomeomorph Y).symm)

theorem onePointHomeomorphFinitePart_coe {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (H : OnePoint X ≃ₜ OnePoint Y) (infinity : H OnePoint.infty=OnePoint.infty) (x : X) :
    ((onePointHomeomorphFinitePart H infinity x : Y) : OnePoint Y)=H x := by
  have equal := (onePointFiniteHomeomorph Y).apply_symm_apply
    ((H.subtype (fun p => by
        rw [← infinity,H.injective.ne_iff])) (onePointFiniteHomeomorph X x))
  exact congrArg Subtype.val equal

def onePointPlaneChartChange (a : ℂ) : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  (Homeomorph.subRight a).onePointCongr.trans onePointComplexInversion

@[simp] theorem onePointPlaneChartChange_at (a : ℂ) :
    onePointPlaneChartChange a a=OnePoint.infty := by
  change onePointComplexInv ((a-a : ℂ) : OnePoint ℂ)=_
  simp

@[simp] theorem onePointPlaneChartChange_infty (a : ℂ) :
    onePointPlaneChartChange a OnePoint.infty=(0 : ℂ) := rfl

theorem compactified_line_in_plane_chart
    (f : ℝ → ℂ) (closed : IsClosedEmbedding f) (a : ℂ) (outside : a∉range f) :
    ∃ g : Metric.sphere (0 : ℂ) 1 → ℂ, IsEmbedding g ∧
      ∀ z, (g z : OnePoint ℂ)=onePointPlaneChartChange a
        (OnePoint.map f (onePointRealComplexCircle.symm z)) := by
  let J := onePointPlaneChartChange a ∘ OnePoint.map f ∘ onePointRealComplexCircle.symm
  have embedded : IsEmbedding J := (onePointPlaneChartChange a).isEmbedding.comp
    ((closed_embedding_onePoint_map closed).comp onePointRealComplexCircle.symm.isEmbedding)
  have finite (z : Metric.sphere (0 : ℂ) 1) : J z≠OnePoint.infty := by
    intro equal
    have argument : OnePoint.map f (onePointRealComplexCircle.symm z)=(a : OnePoint ℂ) :=
      (onePointPlaneChartChange a).injective (equal.trans (onePointPlaneChartChange_at a).symm)
    generalize onePointRealComplexCircle.symm z=p at argument
    induction p using OnePoint.rec with
    | infty => exact OnePoint.infty_ne_coe a argument
    | coe r => exact outside ⟨r,OnePoint.coe_eq_coe.mp argument⟩
  let k : Metric.sphere (0 : ℂ) 1 → {p : OnePoint ℂ // p≠OnePoint.infty} :=
    fun z => ⟨J z,finite z⟩
  have embeddedK : IsEmbedding k :=
    (Topology.IsEmbedding.of_comp_iff (f := k) Topology.IsEmbedding.subtypeVal).mp embedded
  let g := (onePointFiniteHomeomorph ℂ).symm ∘ k
  refine ⟨g,(onePointFiniteHomeomorph ℂ).symm.isEmbedding.comp embeddedK,?_⟩
  intro z
  exact congrArg Subtype.val ((onePointFiniteHomeomorph ℂ).apply_symm_apply (k z))

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.onePointHomeomorphFinitePart
#print axioms TwoAxisHelicoid.compactified_line_in_plane_chart
