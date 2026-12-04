import TwoAxisHelicoid.PaperAllHeightPowerCharts
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology
open scoped Topology Manifold
noncomputable section

/-- Radial contraction in a harmonic power chart connects a neighborhood
of the vertex in the real level to the vertex within that same level. -/
theorem power_chart_level_component_mem_nhds {X : Type*} [TopologicalSpace X]
    {h : X → ℝ} {c : ℝ} (p : h ⁻¹' {c}) (e : OpenPartialHomeomorph X ℂ)
    {m : ℕ} (src : (p:X) ∈ e.source) (center : e p = 0)
    (model : ∀ᶠ q in 𝓝 (p:X), h q = h p + (e q ^ m).re) :
    connectedComponent p ∈ 𝓝 p := by
  have zeroT : (0:ℂ) ∈ e.target := center ▸ e.map_source src
  have invzero : e.symm 0 = (p:X) := by rw [←center,e.left_inv src]
  have back : Tendsto e.symm (𝓝 0) (𝓝 (p:X)) := invzero ▸ (e.symm.continuousAt zeroT).tendsto
  have near : ∀ᶠ z : ℂ in 𝓝 0, z ∈ e.target ∧ h (e.symm z) = h p + (z ^ m).re := by
    filter_upwards [e.open_target.mem_nhds zeroT,back.eventually model] with z zt eq
    exact ⟨zt,by rwa [e.right_inv zt] at eq⟩
  obtain ⟨r,rp,prop⟩ := Metric.mem_nhds_iff.mp near
  have eball : ∀ᶠ q in 𝓝 (p:X), e q ∈ ball (0:ℂ) r :=
    (e.continuousAt src).eventually (center.symm ▸ ball_mem_nhds (0:ℂ) rp)
  filter_upwards [continuous_subtype_val.continuousAt.eventually
    (eball.and (e.open_source.mem_nhds src))] with q hq
  have qeq := (prop hq.1).2
  rw [e.left_inv hq.2] at qeq
  have vanish : ((e q)^m).re = 0 := by
    have same : h q = h p := (show h q = c from q.property).trans (show h p = c from p.property).symm
    linarith
  let v := fun t : unitInterval => (t.1:ℂ)*e q
  have cv : Continuous v := (Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const
  have ins (t : unitInterval) : v t ∈ ball 0 r := by
    rw [mem_ball_zero_iff]
    change ‖(t.1:ℂ)*e q‖ < r
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg t.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans_lt (mem_ball_zero_iff.mp hq.1)
  have onlevel (t : unitInterval) : h (e.symm (v t)) = c := by
    rw [(prop (ins t)).2]
    change h p + (((t.1:ℂ)* e q)^m).re = c
    rw [mul_pow,←Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,vanish,mul_zero,zero_mul,sub_zero,add_zero]
    exact p.property
  let path : unitInterval → h ⁻¹' {c} := fun t => ⟨e.symm (v t),onlevel t⟩
  have ct : Continuous path := (e.symm.continuousOn.comp_continuous cv fun t => (prop (ins t)).1).subtype_mk _
  have begin : path 0 = p := by apply Subtype.ext; change e.symm (((0:unitInterval).1:ℂ)*e q) = (p:X); simpa using invzero
  have last : path 1 = q := by apply Subtype.ext; change e.symm (((1:unitInterval).1:ℂ)*e q) = (q:X); simpa using e.left_inv hq.2
  exact (isPreconnected_range ct).subset_connectedComponent ⟨0,begin⟩ ⟨1,last⟩

/-- Even at a critical value, the connected components of an actual plane
section of a raw paper surface are open in that plane section. -/
theorem PaperSurface.all_height_components_open (s : PaperSurface) (F : HelicoidSpatialFrame)
    (c : ℝ) (p : (fun q:s.carrier => F.homeo (s.position q) 2) ⁻¹' {c}) :
    IsOpen (connectedComponent p) := by
  apply isOpen_iff_mem_nhds.mpr
  intro q hq
  obtain ⟨e,m,_,src,center,model⟩ := s.all_height_power_charts F q
  rw [connectedComponent_eq hq]
  exact power_chart_level_component_mem_nhds q e src center model
end
end TwoAxisHelicoid.Paper

#print axioms TwoAxisHelicoid.Paper.PaperSurface.all_height_components_open

