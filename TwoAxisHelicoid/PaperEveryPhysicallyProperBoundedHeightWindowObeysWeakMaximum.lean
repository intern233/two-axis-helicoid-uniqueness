import TwoAxisHelicoid.PaperTheCKMRComparisonIsLocalToEachPhysicalHeightWindow
import TwoAxisHelicoid.PaperPhysicalClosedSubslabEscapesOnEveryActualDisk
import TwoAxisHelicoid.ConformalDomainStability
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace
/-- On an arbitrary conformal harmonic physical disk, the weak maximum
principle inside a closed, finite interior height window requires only
spatial properness there. Both the physical domain and its whole height
range can be unbounded. -/
theorem proper_actual_physical_disk_window_has_the_weak_maximum_principle
    {W:ℂ→E3}(geo:∀z∈complexUnitDisk,HarmonicAt W z ∧
      (inner ℝ (fderiv ℝ W z 1) (fderiv ℝ W z I)=0 ∧ ‖fderiv ℝ W z 1‖=‖fderiv ℝ W z I‖) ∧ Injective (fderiv ℝ W z))
    {m:E3}(axis:m=e1 ∨ m=e3){b c:ℝ}
    (esc:∀T:ℝ,∃r<1,∀z∈complexUnitDisk,r<‖z‖→inner ℝ (W z) m∈Icc b c→T<‖W z‖)
    {u:ℂ→ℝ}(pu:HarmonicOnNhd u complexUnitDisk){B δ:ℝ}
    (bounded:∀z∈complexUnitDisk,u z≤B)(caps:∀z∈complexUnitDisk,inner ℝ (W z) m∉Ioo b c→u z≤δ):
    ∀z∈complexUnitDisk,u z≤δ:=by
  have coords:∃i j k:Fin 3,(∀y:E3,inner ℝ y m=y k) ∧ ∀f:Fin 3→ℝ,∑s,f s=f i+f j+f k:=by
    rcases axis with rfl|rfl
    · refine ⟨1,2,0,fun y=>?_,fun f=>?_⟩
      · simp [inner_eq_dot,e1,dotProduct,Fin.sum_univ_three]
      · rw [Fin.sum_univ_three];ring
    · exact ⟨0,1,2,inner_e3,Fin.sum_univ_three⟩
  obtain ⟨i,jj,k,hk,sum⟩:=coords
  let C:=fun (i:Fin 3) (z:ℂ)=>(W z) i
  have forms(z:ℂ)(hz:z∈complexUnitDisk): (∀i,HarmonicAt (C i) z) ∧
      ((planePartial 1 (C i) z)^2+(planePartial 1 (C jj) z)^2+(planePartial 1 (C k) z)^2=
      (planePartial I (C i) z)^2+(planePartial I (C jj) z)^2+(planePartial I (C k) z)^2) ∧
      planePartial 1 (C i) z*planePartial I (C i) z+planePartial 1 (C jj) z*planePartial I (C jj) z+
      planePartial 1 (C k) z*planePartial I (C k) z=0:=by
    obtain ⟨harm,lengths,orth⟩:=euclidean_coordinate_data_of_harmonic_conformal (geo z hz).1 (geo z hz).2.1
    change (∑i:Fin 3,(planePartial 1 (C i) z)^2)=(∑i:Fin 3,(planePartial I (C i) z)^2) at lengths
    change (∑i:Fin 3,planePartial 1 (C i) z*planePartial I (C i) z)=0 at orth
    rw [sum,sum] at lengths
    rw [sum] at orth
    exact ⟨harm,lengths,orth⟩
  have height(z:ℂ):inner ℝ (W z) m=C k z:=hk _
  apply proper_bounded_height_windows_obey_harmonic_weak_maximum
    (fun z hz=>(forms z hz).1 i) (fun z hz=>(forms z hz).1 jj) (fun z hz=>(forms z hz).1 k) pu
    (fun z hz=>(forms z hz).2.1) (fun z hz=>(forms z hz).2.2) _ bounded
    (fun z hz out=>caps z hz (by rwa [height]))
  intro B
  let K:=max |b| |c|
  let T:=Real.sqrt (max B 0+K^2)
  obtain ⟨r,r1,out⟩:=esc T
  refine ⟨r,r1,?_⟩
  intro z hz rz hgt
  have ht:T<‖W z‖:=out _ hz rz ((height z).symm ▸ hgt)
  have split:‖W z‖^2=(C i z)^2+(C jj z)^2+(C k z)^2:=by
    rw [←real_inner_self_eq_norm_sq,inner_eq_dot,dotProduct,sum]
    dsimp [C];ring
  have hK:|C k z|≤K:=abs_le.mpr ⟨by dsimp [K];linarith [hgt.1,neg_abs_le b,le_max_left |b| |c|],by dsimp [K];linarith [hgt.2,le_abs_self c,le_max_right |b| |c|]⟩
  have sq: (C k z)^2≤K^2:=sq_le_sq.mpr (hK.trans (le_abs_self _))
  have r2:T^2<‖W z‖^2:=sq_lt_sq' (by linarith [Real.sqrt_nonneg (max B 0+K^2)]) ht
  have eq:T^2=max B 0+K^2:=Real.sq_sqrt (add_nonneg (le_max_right _ _) (sq_nonneg _))
  nlinarith [le_max_left B 0]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.proper_actual_physical_disk_window_has_the_weak_maximum_principle
