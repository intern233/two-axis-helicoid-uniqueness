import TwoAxisHelicoid.PaperSpinMarkedTimeSurface
import TwoAxisHelicoid.Vendor.Plateau.Analysis.Complex.Univalent

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Complex Manifold Topology
open scoped Manifold ContDiff
local notation "Cp" => 𝓘(ℂ,ℂ)
variable {X Z : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold Cp ω X]
  [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold Cp ω Z]

theorem spinHolomorphicHomeomorph_inverse (H : X ≃ₜ Z) (hH : ContMDiff Cp Cp ω H) : ContMDiff Cp Cp ω H.symm := by
  intro z
  let x := H.symm z
  let a := chartAt ℂ x
  let b := chartAt ℂ z
  let e := (a.symm.trans H.toOpenPartialHomeomorph).trans b
  have hX : x∈a.source := mem_chart_source ℂ x
  have hZ : z∈b.source := mem_chart_source ℂ z
  have bz : b z∈e.target := by
    refine ⟨b.map_source hZ,?_,?_⟩
    · exact mem_univ _
    · change H.symm (b.symm (b z))∈a.source
      rwa [b.left_inv hZ]
  have d : DifferentiableOn ℂ e e.source := by
    intro u hu
    have da := (contMDiffOn_chart_symm (I:=Cp) (n:=ω) (x:=x)).contMDiffAt (a.open_target.mem_nhds hu.1.1)
    have db := (contMDiffOn_chart (I:=Cp) (n:=ω) (x:=z)).contMDiffAt (b.open_source.mem_nhds hu.2)
    have hc := contMDiffAt_iff_contDiffAt.mp (db.comp u ((hH _).comp u da))
    exact (hc.differentiableAt (by simp)).differentiableWithinAt
  have dinv := Complex.differentiableOn_symm_of_differentiableOn e d
  have di := (dinv.analyticAt (e.open_target.mem_nhds bz)).contDiffAt (n:=ω)
  apply contMDiffAt_iff.mpr
  refine ⟨H.symm.continuous.continuousAt,?_⟩
  simp only [modelWithCornersSelf_coe,range_id,contDiffWithinAt_univ]
  exact di

def spinHolomorphicHomeomorph (H : X ≃ₜ Z) (hH : ContMDiff Cp Cp ω H) : X ≃ₘ^ω⟮Cp,Cp⟯ Z where
  toEquiv := H.toEquiv
  contMDiff_toFun := hH
  contMDiff_invFun := spinHolomorphicHomeomorph_inverse H hH

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinHolomorphicHomeomorph
