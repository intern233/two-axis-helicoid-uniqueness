import TwoAxisHelicoid.PaperPositiveFluxBlowupComponent
import TwoAxisHelicoid.PaperHighCurvatureSeedNearPolarMark
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace
/-- A point of very high curvature already close to the marked point can
be improved to a controlled blowup pair without losing that closeness,
including in the physical conjugate coordinate of the actual leaf. -/
theorem nested_physical_blowup_component_from_seed :
    ∃c:ℝ,0<c ∧ 80*c<1/32 ∧ ∀(Z:ℂ→E3)(F:ℂ→ℂ)(φ:E3→ℝ)(m:E3)(b:ℝ)(_unit:‖m‖=1)
    (_emb:Topology.IsEmbedding (fun q:cm1OpenDisk 1=>Z q))
    (_geo:∀z∈complexUnitDisk,HarmonicAt Z z ∧
      (inner ℝ (fderiv ℝ Z z 1) (fderiv ℝ Z z I)=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) ∧ Injective (fderiv ℝ Z z))
    (_an:AnalyticOnNhd ℂ F complexUnitDisk)(_rep:∀w∈complexUnitDisk,(F w).re=inner ℝ (Z w) m ∧ (F w).im=φ (Z w)+b)
    (_cl:∀z∈closure (range (fun q:cm1OpenDisk 1=>Z q)),0 < inner ℝ z m → z∈range (fun q:cm1OpenDisk 1=>Z q))
    (p z:cm1OpenDisk 1)(H:ℝ),1≤H →
    let K:=surfaceCurvatureScale (physicalDiskCartesian Z)
    0<K p → 3*(K p)⁻¹ < inner ℝ (Z p) m → 2*H^2*K p<K z →
    HasShortPhysicalPath (fun t:cm1OpenDisk 1=>Z t) p z ((K p)⁻¹/(32*H^2)) →
    ∃q:cm1OpenDisk 1,2*H^2*K p<K q ∧
      HasShortPhysicalPath (fun t:cm1OpenDisk 1=>Z t) p q (2*(K p)⁻¹/H) ∧
      |φ (Z q)-φ (Z p)|≤8*(K p)⁻¹/H ∧
      (∀w:cm1OpenDisk 1,HasShortPhysicalPath (fun t:cm1OpenDisk 1=>Z t) q w (H/K q) → K w≤2*K q) ∧
      ∀w∈connectedComponentIn ((fun t:cm1OpenDisk 1=>Z t) ⁻¹' ball (Z q) (c/K q)) q,
        HasShortPhysicalPath (fun t:cm1OpenDisk 1=>Z t) q w (80*dist (Z w) (Z q)) ∧ K w≤2*K q:=by
  obtain ⟨c,cp,cs,selectC⟩:=positive_disk_flux_controlled_blowup_component
  refine ⟨c,cp,cs,?_⟩
  intro Z F φ m b unit emb geo an rep cl p z H one K kp room high edge
  have hp:0<H:=zero_lt_one.trans_le one
  have kz:0<K z:=lt_trans (by positivity) high
  have near0:(K p)⁻¹/(32*H^2)≤(K p)⁻¹/H:=by
    exact div_le_div_of_nonneg_left (inv_pos.mpr kp).le hp (by nlinarith [sq_nonneg (H-1)])
  have scale:(K p)⁻¹/H≤(K p)⁻¹:=div_le_self (inv_pos.mpr kp).le one
  have double:2*H/K z≤(K p)⁻¹/H:=by
    rw [div_le_div_iff₀ kz hp,←div_eq_inv_mul,le_div_iff₀ kp]
    linarith
  have inc:=real_inner_le_norm (Z p-Z z) m
  rw [inner_sub_left,unit,mul_one,←dist_eq_norm,dist_comm] at inc
  have h:4*H/K z < inner ℝ (Z z) m:=by
    linarith [edge.dist_le,show 4*H/K z=2*(2*H/K z) by ring]
  obtain ⟨q,grow,path,_,control,chords⟩:=selectC Z F φ m b unit emb geo an rep cl z H one kz h
  have join:= (edge.mono near0).trans_double (path.mono double)
  have finalPath:HasShortPhysicalPath (fun t:cm1OpenDisk 1=>Z t) p q (2*(K p)⁻¹/H):=by
    rwa [mul_div_assoc]
  refine ⟨q,high.trans_le grow,finalPath,?_,control,chords⟩
  obtain ⟨γ,k,cb,lip⟩:=finalPath
  have flux:=embedded_disk_flux_along_lipschitz_physical_path Z F φ m b unit emb geo an rep _ lip (fun t=>mem_range_self (γ t))
  simp only [comp_apply,Path.target,Path.source] at flux
  exact flux.trans ((mul_le_mul_of_nonneg_left cb (by norm_num : (0:ℝ)≤4)).trans_eq (by ring))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.nested_physical_blowup_component_from_seed
