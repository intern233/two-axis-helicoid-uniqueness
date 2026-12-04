import TwoAxisHelicoid.PaperSpinLocalBeltramiFamily
import TwoAxisHelicoid.PaperSpinBeltramiExtendGerm

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology
open scoped ContDiff

def SpinLocalBeltramiFamily.restrictOfEq {μ ν : ℝ × ℂ → ℂ} {p : ℝ} (C : SpinLocalBeltramiFamily ν p)
    (T : Set ℝ) (hT : IsOpen T) (hp : p∈T) (V : Set ℂ) (hV : IsOpen V) (h0 : (0 : ℂ)∈V)
    (he : ∀ t∈T, ∀ z∈V, ν (t,z)=μ (t,z)) : SpinLocalBeltramiFamily μ p := by
  let e : (C.time ∩ T : Set ℝ) → C.time := fun t => ⟨t.1,t.2.1⟩
  let E : (C.time ∩ T : Set ℝ) × ℂ → C.time × ℂ := fun v=> (e v.1,v.2)
  have ec : Continuous e := continuous_subtype_val.subtype_mk _
  have Ec : Continuous E := (ec.comp continuous_fst).prodMk continuous_snd
  exact {
    time := C.time ∩ T
    time_open := C.time_open.inter hT
    center := ⟨C.center,hp⟩
    disk := C.disk ∩ V
    disk_open := C.disk_open.inter hV
    origin := ⟨C.origin,h0⟩
    chart := fun t => C.chart (e t)
    dz := fun t=> C.dz (e t)
    dz_ne := fun t => C.dz_ne (e t)
    chart_joint := C.chart_joint.comp (f:=E) Ec
    inv_joint := C.inv_joint.comp (f:=E) Ec
    dz_joint := C.dz_joint.comp (f:=E) Ec
    beltrami := fun t z hz => (he t.1 t.2.2 z hz.2) ▸ C.beltrami (e t) z hz.1 }

theorem spinLocalBeltramiFamily_of_smooth_germ {μ : ℝ × ℂ → ℂ} {p : ℝ} {S : Set (ℝ × ℂ)}
    (hS : IsOpen S) (hp : (p,(0:ℂ))∈S) (hμ : ContDiffOn ℝ ∞ μ S) (hz : ∀ z, (p,z)∈S → μ (p,z)=0) :
    Nonempty (SpinLocalBeltramiFamily μ p) := by
  obtain ⟨ν,hν,h0,he⟩ := spinBeltrami_extend_germ μ S hS hp hμ hz
  obtain ⟨C⟩ := spinLocalBeltramiFamily_of_smooth hν h0
  obtain ⟨T,V,hT,ht,hV,hv,hs⟩ := mem_nhds_prod_iff'.mp he
  exact ⟨C.restrictOfEq T hT ht V hV hv (fun _ hq _ hw=> hs ⟨hq,hw⟩)⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinLocalBeltramiFamily_of_smooth_germ
