import TwoAxisHelicoid.PaperSpinBeltramiDiskGauge

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology
open scoped ContDiff ComplexConjugate

theorem spinGauge_change_linear {c m : ℂ} (hc : ‖c‖<1) (hm : ‖m‖<1) (D : ℂ) :
    (spinWirtingerLinear D (spinBeltramiGauge c m*D)).comp (spinWirtingerLinear 1 c) =
    spinWirtingerLinear (D*(1+spinBeltramiGauge c m*conj c)) (m*(D*(1+spinBeltramiGauge c m*conj c))) := by
  ext y
  change D*(1*y+c*conj y)+(spinBeltramiGauge c m*D)*conj (1*y+c*conj y) =
    D*(1+spinBeltramiGauge c m*conj c)*y+(m*(D*(1+spinBeltramiGauge c m*conj c)))*conj y
  simp only [one_mul,map_add,map_mul,Complex.conj_conj]
  linear_combination D*conj y*(spinGauge_recompose hc hm)

theorem spinGauge_family_smooth {ν : ℝ × ℂ → ℂ} (hν : ContDiff ℝ ∞ ν) (hn : ∀ x, ‖ν x‖<1)
    {c : ℂ} (hc : ‖c‖<1) : ContDiff ℝ ∞ (fun v : ℝ × ℂ => spinBeltramiGauge c (ν v)) :=
  by
    change ContDiff ℝ ∞ (fun v => (ν v - c) / (1-conj c * ν v))
    simp only [div_eq_mul_inv]
    exact (hν.sub contDiff_const).mul ((contDiff_const.sub (contDiff_const.mul hν)).inv (fun v => spinGauge_denominator_ne hc (hn v)))

def SpinLocalBeltramiFamily.fromGauge {ν : ℝ × ℂ → ℂ} (hν : ContDiff ℝ ∞ ν) (hn : ∀ x, ‖ν x‖<1)
    {p : ℝ} {c : ℂ} (hc : ‖c‖<1)
    (C : SpinLocalBeltramiFamily (fun v=>spinBeltramiGauge c (ν (v.1,(spinGaugePlane c hc).symm v.2))) p) :
    SpinLocalBeltramiFamily ν p := by
  let e := spinGaugePlane c hc
  let E : C.time × ℂ → C.time × ℂ := fun x=> (x.1,e x.2)
  have hE : Continuous E := continuous_fst.prodMk (e.continuous.comp continuous_snd)
  let V : C.time × ℂ → ℝ × ℂ := fun x=> (x.1.1,x.2)
  have hV : Continuous V := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  refine {
    time := C.time
    time_open := C.time_open
    center := C.center
    disk := e ⁻¹' C.disk
    disk_open := C.disk_open.preimage e.continuous
    origin := ?_
    chart := fun t=>e.toHomeomorph.trans (C.chart t)
    dz := fun t z => C.dz t (e z) * (1+spinBeltramiGauge c (ν (t.1,z))*conj c)
    dz_ne := fun t z=>mul_ne_zero (C.dz_ne t (e z)) (spinGauge_dz_factor_ne hc (hn (t.1,z)))
    chart_joint := C.chart_joint.comp (f:=E) hE
    inv_joint := e.symm.continuous.comp C.inv_joint
    dz_joint := (C.dz_joint.comp (f:=E) hE).mul
      (continuous_const.add ((((spinGauge_family_smooth hν hn hc).continuous.comp hV)).mul continuous_const))
    beltrami := ?_ }
  · change e 0 ∈ C.disk
    rw [map_zero]
    exact C.origin
  · intro t z hz
    have hd := (C.beltrami t (e z) hz).comp z (spinGaugePlane_deriv hc z)
    change HasFDerivAt (⇑(C.chart t) ∘ ⇑e)
      ((spinWirtingerLinear (C.dz t (e z)) (spinBeltramiGauge c (ν (t.1,e.symm (e z)))*C.dz t (e z))).comp (spinWirtingerLinear 1 c)) z at hd
    rw [e.symm_apply_apply,spinGauge_change_linear hc (hn (t.1,z))] at hd
    exact hd

theorem spinLocalBeltramiFamily_of_arbitrary_smooth_germ {μ : ℝ × ℂ → ℂ} {p : ℝ} {S : Set (ℝ × ℂ)}
    (hS : IsOpen S) (hp : (p,(0:ℂ))∈S) (hμ : ContDiffOn ℝ ∞ μ S) (hn : ‖μ (p,0)‖<1) :
    Nonempty (SpinLocalBeltramiFamily μ p) := by
  obtain ⟨ν,hν,hun,he⟩ := spinBeltrami_extend_disk_germ μ S hS hp hμ hn
  let c := ν (p,0)
  have hc : ‖c‖<1 := hun _
  let e := spinGaugePlane c hc
  let F : ℝ × ℂ → ℂ := fun v=> spinBeltramiGauge c (ν (v.1,e.symm v.2))
  have hF : ContDiff ℝ ∞ F := (spinGauge_family_smooth hν hun hc).comp
    (contDiff_fst.prodMk (e.symm.toContinuousLinearMap.contDiff.comp contDiff_snd))
  have hz : F (p,0)=0 := by simp [F,spinBeltramiGauge,c]
  obtain ⟨C⟩ := spinLocalBeltramiFamily_of_center_zero hF hz
  let C' := C.fromGauge hν hun hc
  obtain ⟨T,V,hT,ht,hV,hv,hs⟩ := mem_nhds_prod_iff'.mp he
  exact ⟨C'.restrictOfEq T hT ht V hV hv (fun _ hq _ hw=> hs ⟨hq,hw⟩)⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinLocalBeltramiFamily_of_arbitrary_smooth_germ
