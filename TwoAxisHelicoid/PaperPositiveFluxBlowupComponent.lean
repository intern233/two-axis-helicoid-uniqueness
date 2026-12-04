import TwoAxisHelicoid.PaperPositiveLeafIntrinsicBlowupPairs
import TwoAxisHelicoid.PaperPhysicalLipschitzPathFlux
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace
/-- The selected blowup center retains the original conjugate flux and
admits short paths on a whole extrinsic connected component. Both
estimates refer to the same center and the same embedded leaf. -/
theorem positive_disk_flux_controlled_blowup_component :
    ∃c:ℝ,0<c ∧ 80*c<1/32 ∧ ∀(Z:ℂ→E3)(F:ℂ→ℂ)(φ:E3→ℝ)(m:E3)(b:ℝ)(_unit:‖m‖=1)
    (_emb:Topology.IsEmbedding (fun q:cm1OpenDisk 1=>Z q))
    (_geo:∀z∈complexUnitDisk,HarmonicAt Z z ∧
      (inner ℝ (fderiv ℝ Z z 1) (fderiv ℝ Z z I)=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) ∧ Injective (fderiv ℝ Z z))
    (_an:AnalyticOnNhd ℂ F complexUnitDisk)(_rep:∀w∈complexUnitDisk,(F w).re=inner ℝ (Z w) m ∧ (F w).im=φ (Z w)+b)
    (_closedSide:∀z∈closure (range (fun q:cm1OpenDisk 1=>Z q)),0 < inner ℝ z m → z∈range (fun q:cm1OpenDisk 1=>Z q))
    (p:cm1OpenDisk 1)(H:ℝ),1≤H →
    let K:=surfaceCurvatureScale (physicalDiskCartesian Z)
    0<K p → 4*H/K p < inner ℝ (Z p) m →
    ∃q:cm1OpenDisk 1,K p≤K q ∧ HasShortPhysicalPath (fun t:cm1OpenDisk 1=>Z t) p q (2*H/K p) ∧
      |φ (Z q)-φ (Z p)|≤8*H/K p ∧
      (∀z:cm1OpenDisk 1,HasShortPhysicalPath (fun t:cm1OpenDisk 1=>Z t) q z (H/K q) → K z≤2*K q) ∧
      ∀z∈connectedComponentIn ((fun t:cm1OpenDisk 1=>Z t) ⁻¹' ball (Z q) (c/K q)) q,
        HasShortPhysicalPath (fun t:cm1OpenDisk 1=>Z t) q z (80*dist (Z z) (Z q)) ∧ K z≤2*K q:=by
  obtain ⟨c,cp,cs,chord⟩:=positive_disk_intrinsically_bounded_chord_arc
  refine ⟨c,cp,cs,?_⟩
  intro Z F φ m b unit emb geo an rep cl p H one K kp room
  have hp:0<H:=zero_lt_one.trans_le one
  obtain ⟨q,grow,near,control⟩:=positive_disk_physical_blowup_pair_selection Z geo emb m unit cl p hp kp
    (by change 2*H/K p < _;linarith [show 0 < H/K p from div_pos hp kp,show 2*H/K p=2*(H/K p) by ring,show 4*H/K p=4*(H/K p) by ring])
  have kq:0<K q:=kp.trans_le grow
  have diff:=real_inner_le_norm (Z p-Z q) m
  rw [inner_sub_left,unit,mul_one,←dist_eq_norm,dist_comm] at diff
  have height:(K q)⁻¹ < inner ℝ (Z q) m:=by
    have lo:(K q)⁻¹≤(K p)⁻¹:=inv_anti₀ kp grow
    have bound:(K p)⁻¹≤H/K p:=by rw [←one_div];exact div_le_div_of_nonneg_right one kp.le
    linarith [near.dist_le,show 2*H/K p=2*(H/K p) by ring,show 4*H/K p=4*(H/K p) by ring,show 0 < H/K p from div_pos hp kp]
  have normc(z:cm1OpenDisk 1)(h:HasShortPhysicalPath (fun t:cm1OpenDisk 1=>Z t) q z ((K q)⁻¹*(1/32))):
      (K q)⁻¹*K z≤2:=by
    have smaller:(K q)⁻¹*(1/32)≤H/K q:=by
      calc
        _ ≤ (K q)⁻¹*H:=mul_le_mul_of_nonneg_left (by linarith) (inv_pos.mpr kq).le
        _ = _:=by rw [div_eq_inv_mul]
    have bd:K z≤2*K q:=control z (h.mono smaller)
    rwa [←div_eq_inv_mul,div_le_iff₀ kq]
  have chords:=chord Z geo emb m unit cl q (K q)⁻¹ (inv_pos.mpr kq) height normc
  refine ⟨q,grow,near,?_,control,?_⟩
  · obtain ⟨γ,k,cb,lip⟩:=near
    have flux:=embedded_disk_flux_along_lipschitz_physical_path Z F φ m b unit emb geo an rep _ lip (fun t=>mem_range_self (γ t))
    simp only [comp_apply,Path.target,Path.source] at flux
    exact flux.trans ((mul_le_mul_of_nonneg_left cb (by norm_num : (0:ℝ)≤4)).trans_eq (by ring))
  · intro z h
    rw [div_eq_mul_inv] at h
    obtain ⟨path,k⟩:=chords z h
    have v:(K q)⁻¹*K z≤2:=k
    rw [←div_eq_inv_mul,div_le_iff₀ kq] at v
    exact ⟨path,v⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.positive_disk_flux_controlled_blowup_component
