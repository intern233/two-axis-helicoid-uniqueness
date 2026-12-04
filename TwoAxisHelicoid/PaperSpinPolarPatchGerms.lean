import TwoAxisHelicoid.PaperSpinPhysicalSaddlePatchTypes
import TwoAxisHelicoid.PaperSpinPuncturedPlaneCylinder

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Manifold
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)
local notation "R2" => ℝ × ℝ
local notation "RR" => ModelWithCorners.prod 𝓘(ℝ) 𝓘(ℝ)
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
variable {A:Set Y} {U C:Set ℂ} {I:Type} {D:ℝ} {H:A ≃ₜ SpinSaddleCylinders I D ⊕ C}

theorem spinCylinder_patch_to_polar (j:U→A) (cj:Continuous j) (p:U)
    (patch:SpinPhysicalCirclePatch A C D I H (j p))
    (recover:∀(z:U)(i:I)(θ:ℝ)(v:Icc (-D) D),H (j z)=Sum.inl (⟨i,(θ:OrientationCircle)⟩,v)→spinLogPolarExp (θ,v.1)=z.1):
    ∃ (F:Y→ℂ) (G:ℂ→Y),ContMDiffAt Rp Rp ∞ F (j p).1 ∧ ContMDiffAt Rp Rp ∞ G p.1 ∧
      ∀ᶠ z in 𝓝 p,F (j z).1=z.1 ∧ G z.1=(j z).1:=by
  obtain ⟨i,θ,v,L,R,hc,lc,sl,sr,tr⟩:=patch
  let w:R2:=(θ,v.1)
  have eq:spinLogPolarExp w=p.1:=recover p i θ v hc
  have realL:ContMDiffAt Rp 𝓘(ℝ,R2) ∞ L (j p).1:=(contMDiffAt_prod_module_iff _).mpr ⟨sl.fst,sl.snd⟩
  have sf:ContMDiffAt Rp Rp ∞ (spinLogPolarExp ∘ L) (j p).1:=spinLogPolar_regular.contMDiff.contMDiffAt.comp _ realL
  have lg:ContDiffAt ℝ ∞ (spinLogPolarAt w) p.1:=eq ▸ spinLogPolarAt_smooth w
  have l0:spinLogPolarAt w p.1=w:=by rw [←eq,spinLogPolarAt_center]
  have sg:ContMDiffAt Rp Rp ∞ (R ∘ spinLogPolarAt w) p.1:=by
    have rh:ContMDiffAt RR Rp ∞ R (spinLogPolarAt w p.1):=by rw [l0];exact sr
    exact rh.comp _ ((contMDiffAt_prod_iff _).mpr ((contMDiffAt_prod_module_iff _).mp lg.contMDiffAt))
  refine ⟨_,_,sf,sg,?_⟩
  have cf:ContinuousAt (fun z:U=>L (j z).1) p:=sl.continuousAt.comp (f:=fun z:U=>(j z).1) (continuous_subtype_val.comp cj).continuousAt
  have loc:∀ᶠ s in 𝓝 (L (j p).1),spinLogPolarAt w (spinLogPolarExp s)=s:=lc ▸ spinLogPolarAt_left w
  filter_upwards [cj.continuousAt tr,cf loc] with z hz inverse
  obtain ⟨a,e,h,de,bd⟩:=hz
  have actual:=recover z i a e h
  have comp:spinLogPolarExp (L (j z).1)=z.1:=by rw [de];exact actual
  refine ⟨comp,?_⟩
  change R (spinLogPolarAt w z.1)=(j z).1
  change spinLogPolarAt w (spinLogPolarExp (L (j z).1))=L (j z).1 at inverse
  rw [←comp,inverse,de]
  exact bd
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinCylinder_patch_to_polar
