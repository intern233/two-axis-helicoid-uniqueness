import TwoAxisHelicoid.PaperActualLogarithmFibers

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Real Filter Topology
open scoped Topology ContDiff

def punctureLogPatch {ι:Type*} (p:ι→ℂ) (o:ℂ) : Set ℂ :=
  {z | ∀ i,(z-p i)/(o-p i) ∈ Complex.slitPlane}

theorem punctureLogPatch_open {ι:Type*} [Finite ι] (p:ι→ℂ) (o:ℂ) : IsOpen (punctureLogPatch p o) := by
  change IsOpen {z:ℂ | ∀ i,(z-p i)/(o-p i)∈Complex.slitPlane}
  simp only [Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro i
  exact Complex.isOpen_slitPlane.preimage (by fun_prop : Continuous (fun z:ℂ=>(z-p i)/(o-p i)))

theorem punctureLogPatch_center {ι:Type*} (p:ι→ℂ) {o:ℂ} (away:∀ i,o≠p i) : o∈punctureLogPatch p o := by
  intro i
  simp [div_self (sub_ne_zero.mpr (away i))]

def punctureLogSection {ι:Type*} (p:ι→ℂ) (o:ℂ) (w:punctureLogFiber p o) (i:ι) (z:ℂ) : ℂ :=
  w.1 i + Complex.log ((z-p i)/(o-p i))

theorem punctureLogSection_center {ι:Type*} (p:ι→ℂ) (o:ℂ) (w:punctureLogFiber p o) (i:ι) :
    punctureLogSection p o w i o=w.1 i := by
  have nz:o-p i≠0:=(w.2 i) ▸ Complex.exp_ne_zero _
  simp [punctureLogSection,div_self nz]

theorem punctureLogSection_lifts {ι:Type*} (p:ι→ℂ) (o:ℂ) (w:punctureLogFiber p o) {z:ℂ}
    (inside:z∈punctureLogPatch p o) (i:ι) : Complex.exp (punctureLogSection p o w i z)=z-p i := by
  have nz:o-p i≠0:=(w.2 i) ▸ Complex.exp_ne_zero _
  have ratio: (z-p i)/(o-p i)≠0:=Complex.slitPlane_ne_zero (inside i)
  rw [punctureLogSection,Complex.exp_add,w.2,Complex.exp_log ratio]
  field_simp

theorem punctureLogSection_derivative {ι:Type*} (p:ι→ℂ) (o:ℂ) (w:punctureLogFiber p o) {z:ℂ}
    (inside:z∈punctureLogPatch p o) (i:ι) :
    HasDerivAt (punctureLogSection p o w i) (z-p i)⁻¹ z := by
  have nz:o-p i≠0:=(w.2 i) ▸ Complex.exp_ne_zero _
  have fr:HasDerivAt (fun u:ℂ=>(u-p i)/(o-p i)) (1/(o-p i)) z:=((hasDerivAt_id z).sub_const _).div_const _
  have H:=(fr.clog (inside i)).const_add (w.1 i)
  change HasDerivAt (fun u=>w.1 i+Complex.log ((u-p i)/(o-p i))) _ z
  convert H using 1
  field_simp

theorem punctureLogSection_smooth {ι:Type*} (p:ι→ℂ) (o:ℂ) (w:punctureLogFiber p o) {z:ℂ}
    (inside:z∈punctureLogPatch p o) (i:ι) : ContDiffAt ℝ ∞ (punctureLogSection p o w i) z := by
  have s:ContDiffAt ℂ ∞ (fun u:ℂ=>(u-p i)/(o-p i)) z:=by fun_prop
  have lg : ContDiffAt ℂ ∞ Complex.log ((z-p i)/(o-p i)):=Complex.contDiffAt_log (inside i)
  have comp:=lg.comp z s
  have total:ContDiffAt ℂ ∞ (punctureLogSection p o w i) z:=contDiffAt_const.add comp
  exact total.restrict_scalars ℝ

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.punctureLogSection_derivative
#print axioms TwoAxisHelicoid.Paper.punctureLogSection_lifts
#print axioms TwoAxisHelicoid.Paper.punctureLogSection_smooth
