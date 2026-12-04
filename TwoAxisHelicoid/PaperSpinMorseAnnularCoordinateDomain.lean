import TwoAxisHelicoid.PaperSpinSurfaceModelAssembly
import TwoAxisHelicoid.PaperSpinPuncturedPlaneCylinder

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Manifold
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)

def spinMorseAnnularOpen (D:ℝ):Set ℂ:={z:ℂ | Real.exp (-D) < ‖z‖ ∧ ‖z‖ < Real.exp D}
def spinMorseAnnularClosed (d:ℝ):Set ℂ:={z:ℂ | Real.exp (-d) ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp d}

theorem spinMorseAnnularOpen_open (D:ℝ):IsOpen (spinMorseAnnularOpen D):=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem spinMorseAnnularOpen_norm (q:SpinPhysicalCylinder):‖(spinCylinderPuncturedPlane q).1‖=Real.exp q.2:=by
  change ‖Real.exp q.2 • orientationRay q.1‖=Real.exp q.2
  rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,orientationRay_norm,mul_one]

def spinMorsePolarPlot {D:ℝ} (q:OrientationCircle×Ioo (-D) D):ℂ:=(spinCylinderPuncturedPlane (q.1,q.2.1)).1

theorem spinMorsePolarPlot_embedding (D:ℝ):Topology.IsEmbedding (spinMorsePolarPlot (D:=D)):=by
  have emb:Topology.IsEmbedding (fun p:OrientationCircle×Ioo (-D) D=>(p.1,p.2.1)):=Topology.IsEmbedding.id.prodMap IsEmbedding.subtypeVal
  exact IsEmbedding.subtypeVal.comp (spinCylinderPuncturedPlane.isEmbedding.comp emb)

theorem spinMorsePolarPlot_range (D:ℝ):range (spinMorsePolarPlot (D:=D))=spinMorseAnnularOpen D:=by
  ext z
  constructor
  · rintro ⟨⟨q,t⟩,rfl⟩
    have n:=spinMorseAnnularOpen_norm (q,t.1)
    change Real.exp (-D)<‖(spinCylinderPuncturedPlane (q,t.1)).1‖ ∧ ‖(spinCylinderPuncturedPlane (q,t.1)).1‖<Real.exp D
    rw [n];exact ⟨Real.exp_lt_exp.mpr t.2.1,Real.exp_lt_exp.mpr t.2.2⟩
  · rintro ⟨low,hi⟩
    have nz:z≠0:=norm_pos_iff.mp ((Real.exp_pos (-D)).trans low)
    let p:=spinCylinderPuncturedPlane.symm ⟨z,nz⟩
    have eq:(spinCylinderPuncturedPlane p).1=z:=congrArg Subtype.val (spinCylinderPuncturedPlane.apply_symm_apply ⟨z,nz⟩)
    have n:‖z‖=Real.exp p.2:=eq ▸ spinMorseAnnularOpen_norm p
    exact ⟨(p.1,⟨p.2,Real.exp_lt_exp.mp (low.trans_eq n),Real.exp_lt_exp.mp (n ▸ hi)⟩),eq⟩

def spinMorseAnnularHomeo (D:ℝ):(OrientationCircle×Ioo (-D) D) ≃ₜ spinMorseAnnularOpen D:=
  (spinMorsePolarPlot_embedding D).toHomeomorph.trans (Homeomorph.setCongr (spinMorsePolarPlot_range D))

def spinMorseAnnularCylSlot {I:Type} (i:I) {D:ℝ} (q:OrientationCircle×Ioo (-D) D):SpinSaddleCylinders I D:=
  (⟨i,q.1⟩,⟨q.2.1,q.2.2.1.le,q.2.2.2.le⟩)

theorem spinMorseAnnularCylSlot_open {I:Type} (i:I) (D:ℝ):Topology.IsOpenEmbedding (spinMorseAnnularCylSlot i (D:=D)):=by
  have pi:Topology.IsOpenEmbedding (fun t:Ioo (-D) D=>(⟨t.1,t.2.1.le,t.2.2.le⟩:Icc (-D) D)):=by
    refine ⟨(Topology.IsEmbedding.inclusion (show Ioo (-D) D⊆Icc (-D) D from fun _ h=>⟨h.1.le,h.2.le⟩)),?_⟩
    have eq:range (fun t:Ioo (-D) D=>(⟨t.1,t.2.1.le,t.2.2.le⟩:Icc (-D) D))=(Subtype.val:Icc (-D) D→ℝ) ⁻¹' Ioo (-D) D:=by
      ext x;exact ⟨fun ⟨t,e⟩=>e ▸ t.2,fun h=>⟨⟨x.1,h⟩,rfl⟩⟩
    rw [eq];exact isOpen_Ioo.preimage continuous_subtype_val
  exact (Topology.IsOpenEmbedding.sigmaMk (σ:=fun _:I=>OrientationCircle) (i:=i)).prodMap pi
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinMorseAnnularCylSlot_open
