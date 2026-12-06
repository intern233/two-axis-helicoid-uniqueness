import TwoAxisHelicoid.PaperTheSquaredCutOnAnyPhysicalOpenLogarithmicMinimalGraphPhaseExtendsByZeroToAContinuouslyDifferentiableHeightAndCubicFluxWithTheExactWeightedEnergyIdentity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology
open scoped Topology ContDiff
theorem every_raised_squared_physical_height_cutoff_has_a_continuous_uniformly_elliptic_weight_on_the_whole_exterior_cylinder_with_the_exact_original_flux_and_dirichlet_identities
    {Ω U:Set ℂ}(op:IsOpen Ω)(h:ℂ→ℝ)(b d l:ℝ)(bd:b<d)(ll:l≤1)
    (graph:∀z∈Ω,ContDiffAt ℝ 2 h z ∧ SublinearSepLogMinimal h z)
    (ell:∀z∈Ω,l≤(sublinearSepLogWeight h z)⁻¹ ∧ (sublinearSepLogWeight h z)⁻¹≤1)
    (wall:∀z∈U,z∉Ω → ∀ᶠ w in 𝓝 z,w∈Ω → h w≤b):
    let a:=fun z:ℂ=>max (h z-d) 0
    let V:=Ω.indicator (fun z=>(a z)^2)
    let F:=Ω.indicator (fun z=>(a z)^3*sublinearSepLogFluxX h z)
    let G:=Ω.indicator (fun z=>(a z)^3*sublinearSepLogFluxY h z)
    ∃k:ℂ→ℝ,∀z∈U,ContinuousAt k z ∧ l≤k z ∧ k z≤1 ∧
      ContDiffAt ℝ 1 V z ∧ ContDiffAt ℝ 1 F z ∧ ContDiffAt ℝ 1 G z ∧
      2*F z=k z*V z*fderiv ℝ V z 1 ∧ 2*G z=k z*V z*fderiv ℝ V z I ∧
      fderiv ℝ F z 1+fderiv ℝ G z I=(3/4)*k z*sublinearSepGradSq V z ∧
      (z∈Ω → ∀w:ℂ,fderiv ℝ V z w=2*a z*fderiv ℝ h z w) ∧ (z∉Ω → fderiv ℝ V z=0):=by
  intro a V F G
  let θ:=fun z:ℂ=>max 0 (min 1 ((h z-b)/(d-b)))
  let weight:=fun z:ℂ=>(sublinearSepLogWeight h z)⁻¹
  let k:=fun z:ℂ=>1+Ω.indicator (fun t=>θ t*(weight t-1)) z
  have actual:=the_squared_height_above_a_raised_floor_on_one_real_open_logarithmic_minimal_graph_phase_and_its_cubic_flux_extend_by_zero_with_their_exact_weighted_dirichlet_identity op h d graph (fun z zu miss=>(wall z zu miss).mono fun w near win=>(near win).trans bd.le)
  refine ⟨k,?_⟩
  intro z zu
  obtain ⟨sv,sf,sg,fx,fy,law,dv,vo⟩:=actual z zu
  by_cases hz:z∈Ω
  · have equal:k=ᶠ[𝓝 z] fun w=>1+θ w*(weight w-1):=eventually_of_mem (op.mem_nhds hz) fun w hw=>by simp [k,hw]
    have edge:0≤θ z ∧ θ z≤1:=⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩
    have we:=ell z hz
    have sm:=(graph z hz).1
    have gs:ContinuousAt θ z:=continuousAt_const.max (continuousAt_const.min ((sm.continuousAt.sub continuousAt_const).div_const (d-b)))
    have ps:=graphSlope_smooth sm 1
    have qs:=graphSlope_smooth sm I
    have es:ContDiffAt ℝ 1 (fun y:ℂ=>Real.exp (-y.re)) z:=(sublinear_sep_exp_neg_re_contDiff.of_le (by simp)).contDiffAt
    have ws:ContDiffAt ℝ 1 (sublinearSepLogWeight h) z:=((contDiffAt_const.add ((es.mul ps).pow 2)).add ((es.mul qs).pow 2)).sqrt (ne_of_gt (by positivity))
    have wc:ContinuousAt weight z:=ws.continuousAt.inv₀ (graphAreaWeight_pos _ _).ne'
    let old:=fun p:ℂ=>1+Ω.indicator (fun w=>(sublinearSepLogWeight h w)⁻¹-1) p
    change 2*F z=old z*V z*fderiv ℝ V z 1 at fx
    change 2*G z=old z*V z*fderiv ℝ V z I at fy
    change fderiv ℝ F z 1+fderiv ℝ G z I=(3/4)*old z*sublinearSepGradSq V z at law
    have products:2*F z=k z*V z*fderiv ℝ V z 1 ∧ 2*G z=k z*V z*fderiv ℝ V z I ∧ fderiv ℝ F z 1+fderiv ℝ G z I=(3/4)*k z*sublinearSepGradSq V z:=by
      by_cases pos:d<h z
      · have one:1≤(h z-b)/(d-b):=(le_div_iff₀ (sub_pos.mpr bd)).mpr (by rw [one_mul];linarith only [pos])
        have ct:θ z=1:=by dsimp only [θ];rw [min_eq_left one,max_eq_right zero_le_one]
        have eq:k z=old z:=by simp [old,k,hz,ct,weight]
        rw [eq];exact ⟨fx,fy,law⟩
      · have cut:a z=0:=max_eq_right (sub_nonpos.mpr (le_of_not_gt pos))
        have vz:V z=0:=by simp [V,hz,cut]
        have fz:F z=0:=by simp [F,hz,cut]
        have gz:G z=0:=by simp [G,hz,cut]
        have dz(w:ℂ):fderiv ℝ V z w=0:=by
          calc fderiv ℝ V z w=2*a z*fderiv ℝ h z w:=dv hz w
               _=0:=by rw [cut];ring
        have sz:sublinearSepGradSq V z=0:=by simp [sublinearSepGradSq,dz]
        exact ⟨by simp [fz,vz],by simp [gz,vz],by simpa only [sz,mul_zero] using law⟩
    refine ⟨(continuousAt_const.add (gs.mul (wc.sub continuousAt_const))).congr_of_eventuallyEq equal,?_,?_,sv,sf,sg,products.1,products.2.1,products.2.2,dv,vo⟩
    · rw [equal.self_of_nhds]
      have ob:θ z*(weight z-1)≥weight z-1:=by nlinarith only [mul_nonneg (sub_nonneg.mpr edge.2) (sub_nonneg.mpr we.2)]
      linarith only [ob,we.1]
    · rw [equal.self_of_nhds]
      have ob:θ z*(weight z-1)≤0:=mul_nonpos_of_nonneg_of_nonpos edge.1 (sub_nonpos.mpr we.2)
      linarith only [ob]
  · have equal:k=ᶠ[𝓝 z] (fun _=>1):=by
      filter_upwards [wall z zu hz] with q bound
      by_cases qi:q∈Ω
      · have th:θ q=0:=max_eq_left ((min_le_right ..).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (bound qi)) (sub_nonneg.mpr bd.le)))
        simp [k,qi,th]
      · simp [k,qi]
    have vz:V z=0:=indicator_of_notMem hz _
    have fz:F z=0:=indicator_of_notMem hz _
    have gz:G z=0:=indicator_of_notMem hz _
    refine ⟨continuousAt_const.congr_of_eventuallyEq equal,equal.self_of_nhds.symm ▸ ll,equal.self_of_nhds.le,sv,sf,sg,by rw [vz,fz];ring,by rw [vz,gz];ring,?_,dv,vo⟩
    have dz:fderiv ℝ V z=0:=vo hz
    change fderiv ℝ F z 1+fderiv ℝ G z I=(3/4)*(1+Ω.indicator (fun w=>(sublinearSepLogWeight h w)⁻¹-1) z)*sublinearSepGradSq V z at law
    simpa [sublinearSepGradSq,dz] using law
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_raised_squared_physical_height_cutoff_has_a_continuous_uniformly_elliptic_weight_on_the_whole_exterior_cylinder_with_the_exact_original_flux_and_dirichlet_identities
