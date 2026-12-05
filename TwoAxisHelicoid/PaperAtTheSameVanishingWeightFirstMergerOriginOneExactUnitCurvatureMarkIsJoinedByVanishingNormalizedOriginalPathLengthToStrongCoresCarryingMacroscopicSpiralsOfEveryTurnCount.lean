import TwoAxisHelicoid.PaperAFirstMergerAdmitsOneVanishingWeightSequenceWithAnExactlyUnitCurvatureMaterialOriginThatIsItselfAGenuineSecondarySingularityAndAPositiveCurvedMarkEscapingAllFiniteIntrinsicWindows
import TwoAxisHelicoid.PaperGenuineSecondaryCurvatureConcentrationAtTheLimitOfARemoteMarkedSequenceIsAlwaysRealizedByStrongCoresWithinVanishingNormalizedTrueMaterialPathLengthOfThoseMarks
set_option maxHeartbeats 850000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

theorem every_first_merger_has_an_exact_unit_curvature_material_mark_with_vanishing_positive_height_curvature_barrier_and_concentric_strong_spiral_cores_joined_by_vanishing_normalized_true_paths_while_a_separated_positive_curved_mark_escapes
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {m:E3}(flat:IsFlatBlowdownPlane D.atlas m 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let κ:=fun i=>surfaceCurvatureScale (fun u=>a i • s.position u)
    ∃n:E3,(n=m ∨ n= -m) ∧ IsFlatBlowdownPlane D.atlas n 0 ∧ ∃w∈D.P,inner ℝ w n=0 ∧ ‖w‖=1 ∧
    ∃(p q:ℕ→s.carrier)(e R:ℕ→ℝ),Tendsto e (D.l:Filter ℕ) (𝓝 0) ∧ Tendsto R (D.l:Filter ℕ) atTop ∧
    let c:=fun i=>κ i (p i)
    let o:=fun i=>X i (p i)
    let Z:=fun i (u:s.carrier)=>c i • (X i u-o i)
    let h:=fun i (u:s.carrier)=>inner ℝ (X i u-o i) n
    let S:=ActualSecondaryCurvatureConcentrations s a (fun i=>(c i)⁻¹) o (D.l:Filter ℕ)
    Tendsto o (D.l:Filter ℕ) (𝓝 w) ∧ Tendsto c (D.l:Filter ℕ) atTop ∧ (0:E3)∈S ∧
    (∀ᶠ i in (D.l:Filter ℕ),∀u:s.carrier,HasShortPhysicalPath (X i) (p i) u (R i)→inner ℝ (X i u) n≤(R i)⁻¹) ∧
    (∀ᶠ i in (D.l:Filter ℕ),∀u:s.carrier,HasShortPhysicalPath (X i) (p i) u (R i/c i)→h i u*κ i u≤e i) ∧
    (∀ᶠ i in (D.l:Filter ℕ),¬HasShortPhysicalPath (X i) (p i) (q i) (R i/c i)) ∧
    (∀M>0,∀ᶠ i in (D.l:Filter ℕ),¬HasShortPhysicalPath (X i) (p i) (q i) (M/c i)) ∧
    (∃y:E3,0< inner ℝ y n ∧ Tendsto (fun i=>Z i (q i)) (D.l:Filter ℕ) (𝓝 y) ∧
      (∃δ>0,∀ᶠ i in (D.l:Filter ℕ),δ≤(c i)⁻¹*κ i (q i)) ∧
      (y∈S ∨ ∃ζ>0,∀z∈S,ζ≤|inner ℝ z n-inner ℝ y n|)) ∧
    ∃(r:ℕ→s.carrier)(δ:ℕ→ℝ),Tendsto δ (D.l:Filter ℕ) (𝓝 0) ∧ Tendsto (fun i=>Z i (r i)) (D.l:Filter ℕ) (𝓝 0) ∧
    Tendsto (fun i=>(c i)⁻¹*κ i (r i)) (D.l:Filter ℕ) atTop ∧
    (∀ᶠ i in (D.l:Filter ℕ),HasShortPhysicalPath (X i) (p i) (r i) (δ i/c i)) ∧
    (∀K>0,∀ᶠ i in (D.l:Filter ℕ),∀u:s.carrier,HasShortPhysicalPath (X i) (r i) u (K/κ i (r i))→κ i u≤2*κ i (r i)) ∧
    ∀N:ℕ,24≤N→∀ρ>0,∃σ L C:ℝ,0<σ ∧ σ≤ρ ∧ 0<L ∧ 1≤C ∧ ∀ᶠ i in (D.l:Filter ℕ),Nonempty (OppositelyOrientedOriginalInterleavingSheets s ν (a i) (r i) (C/κ i (r i)) L N σ) := by
  intro X κ
  obtain ⟨n,sg,cn,w,ws,wh,wu,p,q,e,R,ez,rg,pw,pc,hit,roof,law,outside,escape,above⟩:=every_first_merger_admits_a_vanishing_weight_sequence_whose_exactly_unit_curvature_material_origin_is_itself_a_genuine_secondary_singularity_and_has_an_intrinsically_escaping_positive_curved_mark_in_one_bounded_window D flat normal
  let c:=fun i=>κ i (p i)
  let o:=fun i=>X i (p i)
  let Z:=fun i (u:s.carrier)=>c i • (X i u-o i)
  have atZero:Tendsto (fun i=>Z i (p i)) (D.l:Filter ℕ) (𝓝 0):=by simp only [Z,o,sub_self,smul_zero];exact tendsto_const_nhds
  have nz:w≠0:=norm_ne_zero_iff.mp (by rw [wu];norm_num)
  obtain ⟨r,δ,dz,rx,rh,path,control⟩:=every_true_secondary_singularity_on_the_limit_of_remote_material_marks_admits_strong_curvature_cores_at_vanishing_normalized_true_path_length_from_the_marks_themselves s D.l D.finer p o nz D.marks.positive (D.marks.shrinks.mono_left D.finer) pc pw atZero hit
  have location:Tendsto (fun i=>X i (r i)) (D.l:Filter ℕ) (𝓝 w):=by
    have sum:Tendsto (fun i=>(c i)⁻¹ • Z i (r i)+o i) (D.l:Filter ℕ) (𝓝 w):=by simpa only [Function.comp_apply,zero_smul,zero_add] using ((tendsto_inv_atTop_zero.comp pc).smul rx).add pw
    exact sum.congr' ((pc.eventually_gt_atTop 0).mono fun i ci=>by dsimp only [Z];rw [smul_smul,inv_mul_cancel₀ ci.ne',one_smul,sub_add_cancel])
  have high:Tendsto (fun i=>κ i (r i)) (D.l:Filter ℕ) atTop:=by
    apply tendsto_atTop_mono' _ _ rh
    filter_upwards [pc.eventually_ge_atTop 1] with i hi
    apply mul_le_of_le_one_left (surfaceCurvatureScale_nonnegative _ _)
    simpa only [inv_one] using inv_anti₀ zero_lt_one hi
  refine ⟨n,sg,cn,w,ws,wh,wu,p,q,e,R,ez,rg,pw,pc,hit,roof,law,outside,escape,above,r,δ,dz,rx,rh,path,control,?_⟩
  intro N n24 ρ rp
  obtain ⟨K,kp,graphs⟩:=one_fixed_intrinsic_curvature_control_radius_for_the_requested_turn_count_and_slope_gives_genuine_macroscopic_original_interleaving_spirals_at_any_remote_high_core n24 rp
  exact graphs s D.marks.positive (D.marks.shrinks.mono_left D.finer) r nz normal location high (control K kp)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_first_merger_has_an_exact_unit_curvature_material_mark_with_vanishing_positive_height_curvature_barrier_and_concentric_strong_spiral_cores_joined_by_vanishing_normalized_true_paths_while_a_separated_positive_curved_mark_escapes
