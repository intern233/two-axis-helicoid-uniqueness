import TwoAxisHelicoid.RadoIsolatedBoundary
import TwoAxisHelicoid.PaperEndMeasurementZeroExtension
import Mathlib.Analysis.Normed.Module.Connected

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Metric Topology
open scoped Topology

/-- An open plane domain with interval vertical sections cannot have an
isolated boundary point. It suffices to assume the interval property on
the vertical line through the selected point. -/
theorem vertical_interval_frontier_not_isolated {U : Set ℂ} (op : IsOpen U) {q : ℂ}
    (vertical : IsPreconnected {t : ℝ | (⟨q.re,t⟩ : ℂ)∈U}) (bd : q∈frontier U) :
    ∃ᶠ z in 𝓝[≠] q, z∈frontier U := by
  intro isolated
  obtain ⟨d,dp,h⟩ := Metric.mem_nhdsWithin_iff.mp isolated
  have cnot : q∉U := fun hq => bd.2 (mem_interior_iff_mem_nhds.mpr (op.mem_nhds hq))
  obtain ⟨p,pu,pd⟩ := ((mem_closure_iff_frequently.mp bd.1).and_eventually
    (ball_mem_nhds q dp)).exists
  let ρ := dist p q
  have positive : 0<ρ := dist_pos.mpr (fun e => cnot (e ▸ pu))
  have sph : sphere q ρ ⊆ U := by
    apply (isConnected_sphere (by simp) q positive.le).isPreconnected.subset_of_closure_inter_subset op
      ⟨p,rfl,pu⟩
    intro z hz
    by_contra no
    have f : z∈frontier U := ⟨hz.1,fun i => no (interior_subset i)⟩
    have dz : dist z q=ρ := hz.2
    exact (h (show z∈ball q d ∩ {q}ᶜ from ⟨dz.trans_lt pd,dist_pos.mp (by rw [dz]; exact positive)⟩)) f
  let u := q+(ρ:ℂ)*I
  let v := q-(ρ:ℂ)*I
  have su : u∈sphere q ρ := by
    change dist (q+(ρ:ℂ)*I) q=ρ
    simp [dist_eq_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_pos positive]
  have sv : v∈sphere q ρ := by
    change dist (q-(ρ:ℂ)*I) q=ρ
    rw [dist_eq_norm,sub_sub_cancel_left,norm_neg,norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos positive]
  have uq : (⟨q.re,q.im+ρ⟩:ℂ)=u := by apply Complex.ext <;> simp [u]
  have vq : (⟨q.re,q.im-ρ⟩:ℂ)=v := by apply Complex.ext <;> simp [v]
  have um : q.im+ρ ∈ {t : ℝ | (⟨q.re,t⟩ : ℂ)∈U} := by
    change (⟨q.re,q.im+ρ⟩:ℂ)∈U
    rw [uq]
    exact sph su
  have vm : q.im-ρ ∈ {t : ℝ | (⟨q.re,t⟩ : ℂ)∈U} := by
    change (⟨q.re,q.im-ρ⟩:ℂ)∈U
    rw [vq]
    exact sph sv
  exact cnot (vertical.ordConnected.out vm um (show q.im ∈ Icc (q.im-ρ) (q.im+ρ) from ⟨by linarith,by linarith⟩))

/-- A zero-extended nonvanishing holomorphic measurement on a sheet
with interval vertical sections excludes finite boundary values of its
height coordinate once the extension is continuous. -/
theorem rado_excludes_vertical_interval_boundary {U : Set ℂ} (op : IsOpen U) {q : ℂ}
    (vertical : IsPreconnected {t : ℝ | (⟨q.re,t⟩ : ℂ)∈U}) {r : ℝ} (rp : 0<r)
    (f : ℂ → ℂ) (cf : ContinuousOn f (closedBall q r))
    (hol : ∀ z∈ball q r, f z≠0 → AnalyticAt ℂ f z)
    (nonzero : ∀ z∈ball q r, f z≠0 ↔ z∈U) : q∉frontier U := by
  intro boundary
  exact (vertical_interval_frontier_not_isolated op vertical boundary)
    (rado_isolated_boundary op f q r rp cf hol nonzero boundary)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.rado_excludes_vertical_interval_boundary
