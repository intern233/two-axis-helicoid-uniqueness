import TwoAxisHelicoid.PaperPoissonExtensionsForTheTwoSlabHeights
import TwoAxisHelicoid.HarmonicPerronEnvelope
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace MeasureTheory
open scoped Topology
/-- Disjoint positive harmonic boundary data imply actual concentration
of the circle distribution at the two slab faces. This is obtained
directly from the positive Poisson kernel and harmonic compactness. -/
theorem two_harmonic_slab_faces_force_poisson_concentration
    {h:ℂ→ℝ}{lo hi:ℝ}(ph:HarmonicOnNhd h complexUnitDisk)
    (range:∀z∈complexUnitDisk,h z∈Ioo lo hi)
    (disj:∀u:ℂ→ℝ,HarmonicOnNhd u complexUnitDisk →
      (∀z∈complexUnitDisk,0≤u z ∧ u z≤h z-lo ∧ u z≤hi-h z) →∀z∈complexUnitDisk,u z=0)
    {ι:Type*}(l:Ultrafilter ι){r:ι→ℝ}(radii:∀i,r i∈Ioo (0:ℝ) 1)(C:Tendsto r (l:Filter ι) (𝓝 1)):
    let b:=fun w=>min (h w-lo) (hi-h w)
    Tendsto (fun i=>Real.circleAverage b 0 (r i)) (l:Filter ι) (𝓝 0) ∧
      ∀z∈complexUnitDisk,Tendsto (fun i=>diskPoissonValue b 0 (r i) ((r i:ℂ)*z)) (l:Filter ι) (𝓝 0):=by
  classical
  intro b
  let V:=fun i z=>diskPoissonValue b 0 (r i) ((r i:ℂ)*z)
  have spec(i:ι):HarmonicOnNhd (V i) complexUnitDisk ∧ V i 0=Real.circleAverage b 0 (r i) ∧
      ∀z∈complexUnitDisk,0≤V i z ∧ V i z≤h ((r i:ℂ)*z)-lo ∧ V i z≤hi-h ((r i:ℂ)*z):=
    minorant_poisson_extension_on_interior_circles ph range (radii i).1 (radii i).2
  have inc(i:ι)(z:ℂ)(hz:z∈complexUnitDisk):(r i:ℂ)*z∈complexUnitDisk:=by
    simpa only [complexUnitDisk,mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (radii i).1] using
      (mul_le_of_le_one_left (norm_nonneg z) (radii i).2.le).trans_lt (by simpa using hz : ‖z‖<1)
  have cap(i:ι)(z:ℂ)(hz:z∈complexUnitDisk):V i z≤hi-lo:=(spec i).2.2 z hz |>.2.1.trans (by linarith [(range _ (inc i z hz)).2])
  have point(z:ℂ)(hz:z∈complexUnitDisk):∃v∈Icc (0:ℝ) (hi-lo),Tendsto (fun i=>V i z) (l:Filter ι) (𝓝 v):=
    by
      have ev:∀ᶠ i in (l:Filter ι),V i z∈Icc (0:ℝ) (hi-lo):=.of_forall (fun i=>⟨((spec i).2.2 z hz).1,cap i z hz⟩)
      exact isCompact_Icc.ultrafilter_le_nhds' (l.map (fun i=>V i z)) ev
  let v:=fun z=>if hz:z∈complexUnitDisk then (point z hz).choose else 0
  have lim(z:ℂ)(hz:z∈complexUnitDisk):Tendsto (fun i=>V i z) (l:Filter ι) (𝓝 (v z)):=by
    dsimp [v];rw [dite_eq_left hz];exact (point z hz).choose_spec.2
  have harm:HarmonicOnNhd v complexUnitDisk:=harmonic_disk_ultrafilter_limit l (fun i=>(spec i).1) cap lim
  have van:=disj v harm (fun z hz=>by
    have rz:Tendsto (fun i=>(r i:ℂ)*z) (l:Filter ι) (𝓝 z):=by
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp C).mul_const z
    have hv:=((ph z hz).1.continuousAt.tendsto.comp rz)
    exact ⟨ge_of_tendsto' (lim z hz) (fun i=>((spec i).2.2 z hz).1),
      le_of_tendsto_of_tendsto' (lim z hz) (hv.sub_const lo) (fun i=>((spec i).2.2 z hz).2.1),
      le_of_tendsto_of_tendsto' (lim z hz) (tendsto_const_nhds.sub hv) (fun i=>((spec i).2.2 z hz).2.2)⟩)
  have all(z:ℂ)(hz:z∈complexUnitDisk):Tendsto (fun i=>V i z) (l:Filter ι) (𝓝 0):=van z hz ▸ lim z hz
  refine ⟨?_,all⟩
  exact (all 0 (by simp)).congr (fun i=>(spec i).2.1)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.two_harmonic_slab_faces_force_poisson_concentration
