import TwoAxisHelicoid.PaperEveryExteriorLipschitzPathFromASecondaryInteriorTracePointHasAUniqueSpatialLiftFollowingGenuineAnalyticDiskGermsIndependentlyOfAllOriginalMaterialMarkChoices
import TwoAxisHelicoid.PaperCanonicalSecondarySpatialPlaqueLiftsAreStableUnderTimeReparametrizationAndPreserveTheStrictHeightOrderOfDistinctInitialSpatialPoints
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace unitInterval
open scoped RealInnerProductSpace Topology ContDiff unitInterval
/-- Transport along any exterior projected path gives an actual bijection
of its two true strict-interior spatial fibers, preserving height order
in both directions. The inverse is realized by running the path backwards. -/
theorem transport_along_each_exterior_lipschitz_path_of_a_secondary_slab_is_a_height_order_preserving_bijection_between_its_true_strict_interior_spatial_fibers
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (p:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀i,0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0)):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (p i))
    let b:=fun i=>a i/t i
    let Y:=fun i=>centeredCurvatureDilation s.position (p i) (b i)
    let Z:=fun i q=>coordinateToEuclidean (Y i q)
    let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
    let H:=fun y:E3=>inner ℝ n y
    let P:=concentrationPlaneProjection flat.1
    let L:=materialSetTrace D.l (fun i=>range (Z i))
    Tendsto o (D.l:Filter ℕ) (𝓝 w) → ∀lo∈S,∀hi∈S,
    H lo<H hi →
    ∃R>0,∀γ:I→E3,Continuous γ → (∀u,H (γ u)=H lo ∧ R<dist (P lo) (P (γ u))) →
      ∀C:ℝ,0≤C → (∀u v:I,dist (P (γ u)) (P (γ v))≤C*dist u v) →
      let K:=fun u:I=>{x:E3|x∈L ∧ P x=P (γ u) ∧ H x∈Ioo (H lo) (H hi)}
      ∃e:K 0 ≃ K 1,(∀x y:K 0,H x.val<H y.val ↔ H (e x).val<H (e y).val) ∧
        ∀x:K 0,∃F:I→E3,Continuous F ∧ F 0=x.val ∧ F 1=(e x).val ∧
          (∀u,F u∈K u) ∧ FollowsActualProjectedLimitDiskGerms s p b D.l P F := by
  classical
  intro o b Y Z S H P L here lo low hi high order
  obtain ⟨R,Rp,track⟩:=each_exterior_lipschitz_path_from_an_actual_strict_secondary_slab_point_has_a_unique_spatial_lift_following_genuine_limit_disk_germs_independently_of_approximating_marks
    D nz wh flat normal p tp tz here lo low hi high order
  refine ⟨R,Rp,?_⟩
  intro γ cγ far C cp sp K
  have bp(i:ℕ):0<b i:=div_pos (D.marks.positive i) (tp i)
  have go(x:K 0):∃F:I→E3,Continuous F ∧ F 0=x.val ∧ (∀u,F u∈K u) ∧ FollowsActualProjectedLimitDiskGerms s p b D.l P F:=by
    obtain ⟨F,_,δ,dp,cf,start,_,points,germs,_,_,_⟩:=track γ cγ far C cp sp x.val x.property.1 x.property.2.1 x.property.2.2
    refine ⟨F,cf,start,?_,germs⟩
    intro u
    exact ⟨(points u).1,(points u).2.1,by constructor <;> linarith only [(points u).2.2.1,(points u).2.2.2,dp]⟩
  choose F cf start along regular using go
  let T:K 0→K 1:=fun x=>⟨F x 1,along x 1⟩
  have same(x y:K 0)(u:I):P (F x u)=P (F y u):=(along x u).2.1.trans (along y u).2.1.symm
  have inj:Injective T:=by
    intro x y eq
    have sameEnd:F x 1=F y 1:=congrArg Subtype.val eq
    have equal:=two_paths_following_true_centered_limit_disk_germs_with_locally_injective_projection_agree_if_they_have_the_same_projection_and_one_common_value bp (cf x) (cf y) (regular x) (regular y) (same x y) sameEnd
    exact Subtype.ext ((start x).symm.trans ((congrFun equal 0).trans (start y)))
  have surj:Surjective T:=by
    intro y
    have distRev(u v:I):dist (σ u) (σ v)=dist u v:=by change dist (1-u.val) (1-v.val)=dist u.val v.val;rw [dist_sub_left]
    obtain ⟨G,_,δ,dp,cG,at0,_,pts,rG,_,_,_⟩:=track (γ ∘ σ) (cγ.comp continuous_symm) (fun u=>far _) C cp
      (fun u v=>(sp (σ u) (σ v)).trans_eq (by rw [distRev])) y.val y.property.1 (by simpa only [comp_apply,symm_zero] using y.property.2.1) y.property.2.2
    have base:G 1∈K 0:=by
      obtain ⟨mem,pr,band⟩:=pts 1
      refine ⟨mem,by simpa only [comp_apply,symm_one] using pr,?_⟩
      constructor <;> linarith only [band.1,band.2,dp]
    let x:K 0:=⟨G 1,base⟩
    let G':=G ∘ σ
    have pr(u:I):P (F x u)=P (G' u):=by
      obtain ⟨_,proj,_⟩:=pts (σ u)
      simpa only [comp_apply,symm_symm,G'] using (along x u).2.1.trans (by simpa only [comp_apply,symm_symm] using proj.symm)
    have eq0:F x 0=G' 0:=by simpa only [G',comp_apply,symm_zero] using start x
    have eq:=two_paths_following_true_centered_limit_disk_germs_with_locally_injective_projection_agree_if_they_have_the_same_projection_and_one_common_value bp (cf x) (cG.comp continuous_symm) (regular x) (rG.comp_time σ continuous_symm) pr eq0
    refine ⟨x,Subtype.ext ?_⟩
    change F x 1=y.val
    simpa only [G',comp_apply,symm_one] using (congrFun eq 1).trans (show G' 1=y.val by simpa only [G',comp_apply,symm_one] using at0)
  let e:=Equiv.ofBijective T ⟨inj,surj⟩
  refine ⟨e,?_,fun x=>⟨F x,cf x,start x,rfl,along x,regular x⟩⟩
  intro x y
  have ord(a:I): H (F x a)<H (F y a) → ∀u,H (F x u)<H (F y u):=genuine_spatial_plaque_lifts_over_the_same_projected_path_preserve_strict_height_order_from_any_one_time_to_every_time bp flat.1 (cf x) (cf y) (regular x) (regular y) (same x y) (a:=a)
  constructor
  · intro low
    exact ord 0 (by rw [start,start];exact low) 1
  · intro low
    have first:=ord 1 low 0
    rwa [start,start] at first
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.transport_along_each_exterior_lipschitz_path_of_a_secondary_slab_is_a_height_order_preserving_bijection_between_its_true_strict_interior_spatial_fibers
