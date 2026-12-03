import TwoAxisHelicoid.PaperRawHeightPoleDegree

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology Bornology
open scoped Topology Manifold ContDiff

/-- A single-valued physical height coordinate that is injective above one
level cannot have a pole of multiplicity greater than one. -/
theorem height_pole_degree_one_of_upper_injection {M : Type*} [TopologicalSpace M]
    (E : PuncturedComplexEnd M) {W : M → ℂ} {n : ℕ} (hn : 0 < n)
    (mer : MeromorphicAt (W ∘ E.coord.symm) 0)
    (ord : meromorphicOrderAt (W ∘ E.coord.symm) 0 = ((-(n:ℤ) : ℤ) : WithTop ℤ))
    {B : ℝ} {S : Set M} (cofinal : S ∈ cocompact M) (inj : InjOn W {x : M | x ∈ S ∧ B < (W x).re}) : n = 1 := by
  by_contra different
  have many : 1 < n := by omega
  obtain ⟨f,k,_,ak,f0,k0,right,_,normal⟩ := meromorphic_pole_power_coordinate mer hn ord
  have kt : Tendsto k (𝓝[≠] (0:ℂ)) (𝓝 (0:ℂ)) := by
    simpa only [k0] using ak.continuousAt.continuousWithinAt.tendsto (s:=({0}ᶜ : Set ℂ))
  have kp : Tendsto k (𝓝[≠] (0:ℂ)) (𝓝[≠] (0:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨kt,?_⟩
    filter_upwards [right.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with w eq nz
    exact fun zero => nz (eq.symm.trans ((congrArg f zero).trans f0))
  let x := fun w => E.coord.symm (k w)
  have lift : ∀ᶠ w in 𝓝[≠] (0:ℂ), f (E.coord (x w)) = w ∧ W (x w) = (w ^ n)⁻¹ ∧ x w ∈ S := by
    filter_upwards [right.filter_mono nhdsWithin_le_nhds,kp.eventually normal,
      kt.eventually (ball_mem_nhds (0:ℂ) E.radius_pos),kp.eventually self_mem_nhdsWithin,kp.eventually (E.from_zero.eventually cofinal)] with w inv eq small nz member
    have mem := E.mem_target_of_ball_ne small nz
    exact ⟨(congrArg f (E.coord.right_inv mem)).trans inv,eq.trans (by rw [inv]),member⟩
  obtain ⟨δ,hδ,near⟩ := Metric.mem_nhdsWithin_iff.mp lift
  obtain ⟨z,w,ne,zp,zd,wp,wd,pow,high⟩ := distinct_small_equal_positive_power many hδ B
  have get {u : ℂ} (up : 0 < ‖u‖) (ud : ‖u‖ < δ) := near
    (show u ∈ ball (0:ℂ) δ ∩ {0}ᶜ from ⟨by rwa [mem_ball,dist_zero_right],norm_pos_iff.mp up⟩)
  obtain ⟨lz,hz,zs⟩ := get zp zd
  obtain ⟨lw,hw,ws⟩ := get wp wd
  have zIn : B < (W (x z)).re := hz ▸ high
  have actual : W (x z) = W (x w) := hz.trans ((congrArg Inv.inv pow).trans hw.symm)
  have wIn : B < (W (x w)).re := actual ▸ zIn
  have points : x z = x w := inj ⟨zs,zIn⟩ ⟨ws,wIn⟩ actual
  exact ne (lz.symm.trans ((congrArg (fun v => f (E.coord v)) points).trans lw))

end TwoAxisHelicoid.Paper
