import TwoAxisHelicoid.PaperSpinMorsePlaneBandTypes

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Complex Function Manifold
open scoped Manifold ContDiff

theorem spinMorsePlane_crop (k:SpinMorsePlaneKind) {s d D:ℝ} (ss:s*s=1) (dp:0<d) (dD:d≤D) (z:ℂ) :
    z∈k.region d ↔ z∈k.region D ∧ |k.height s z|≤d := by
  cases k with
  | regular=>simp [SpinMorsePlaneKind.region]
  | extremum=>
    change z∈closedBall 0 (Real.sqrt d) ↔ z∈closedBall 0 (Real.sqrt D) ∧ |s*‖z‖^2|≤d
    rw [abs_mul,spinSaddleSign_abs ss,one_mul,abs_of_nonneg (sq_nonneg _),mem_closedBall,mem_closedBall,dist_zero_right,
      ←sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),Real.sq_sqrt dp.le,←sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),Real.sq_sqrt (dp.le.trans dD)]
    exact ⟨fun h=>⟨h.trans dD,h⟩,fun h=>h.2⟩
  | saddle=>
    change |spinPlanarMorseHeight z-0|≤d ↔ |spinPlanarMorseHeight z-0|≤D ∧ |s*spinPlanarMorseHeight z|≤d
    rw [sub_zero,abs_mul,spinSaddleSign_abs ss,one_mul]
    exact ⟨fun h=>⟨h.trans dD,h⟩,fun h=>h.2⟩

theorem spinMorsePlane_compact (k:SpinMorsePlaneKind) {d:ℝ} (small:k=.saddle → d<1/4) : IsCompact (k.region d) := by
  cases k with
  | regular=>exact isCompact_empty
  | extremum=>exact isCompact_closedBall _ _
  | saddle=>
    have hk:(1:ℝ)<2:=by norm_num
    have W:IsCompact {z:ℂ | spinPlanarMorseHeight z≤(2:ℝ)*(2-1)}:=
      spinPlanarOuter_disk hk ▸ (isCompact_closedBall (0:ℂ) (Real.sqrt 2)).image (spinPlanarOuterDif hk).continuous
    apply W.of_isClosed_subset (isClosed_le ((spinPlanarMorseHeight_smooth.continuous.sub continuous_const).abs) continuous_const)
    intro z hz
    change |spinPlanarMorseHeight z-0|≤d at hz
    change spinPlanarMorseHeight z≤2*(2-1)
    linarith [(abs_le.mp hz).2,small rfl]

abbrev SpinMorseModelParameter (k:SpinMorsePlaneKind) (I:Type) (d:ℝ) := SpinSaddleCylinders I d ⊕ k.region d

def spinMorseTimeInclude {d D:ℝ} (dD:d≤D) (t:Icc (-d) d):Icc (-D) D:=⟨t.1,(neg_le_neg dD).trans t.2.1,t.2.2.trans dD⟩

def spinMorseModelInclude (k:SpinMorsePlaneKind) (I:Type) {d D:ℝ} (dp:0<d) (dD:d≤D) :
    SpinMorseModelParameter k I d → SpinMorseModelParameter k I D :=
  Sum.map (fun q=>(q.1,spinMorseTimeInclude dD q.2))
    (fun z=>⟨z.1,((spinMorsePlane_crop k (s:=1) (by norm_num) dp dD z.1).mp z.2).1⟩)

theorem spinMorseModelInclude_continuous (k:SpinMorsePlaneKind) (I:Type) {d D:ℝ} (dp:0<d) (dD:d≤D) :
    Continuous (spinMorseModelInclude k I dp dD) := by
  apply continuous_sumMap.mpr
  exact ⟨continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _),continuous_subtype_val.subtype_mk _⟩

theorem spinMorseModelInclude_injective (k:SpinMorsePlaneKind) (I:Type) {d D:ℝ} (dp:0<d) (dD:d≤D) :
    Injective (spinMorseModelInclude k I dp dD) := by
  rintro (a|z) (b|w) eq
  · have both:=Sum.inl.inj eq
    exact congrArg Sum.inl (Prod.ext (congrArg (fun q:SpinSaddleCylinders I D=>q.1) both) (Subtype.ext (congrArg (fun q:SpinSaddleCylinders I D=>q.2.1) both)))
  · cases eq
  · cases eq
  · exact congrArg Sum.inr (Subtype.ext (congrArg (fun u:k.region D=>u.1) (Sum.inr.inj eq)))

theorem spinMorseModelInclude_height (k:SpinMorsePlaneKind) (I:Type) {d D:ℝ} (dp:0<d) (dD:d≤D) (s:ℝ) (p:SpinMorseModelParameter k I d) :
    k.read s (spinMorseModelInclude k I dp dD p)=k.read s p:=by cases p <;> rfl

theorem spinMorseModelInclude_range (k:SpinMorsePlaneKind) (I:Type) {s d D:ℝ} (ss:s*s=1) (dp:0<d) (dD:d≤D) (q:SpinMorseModelParameter k I D) :
    q∈range (spinMorseModelInclude k I dp dD) ↔ |k.read s q|≤d := by
  rcases q with ⟨z,t⟩|z
  · constructor
    · rintro ⟨(⟨w,u⟩|b),eq⟩
      · have time:u.1=t.1:=congrArg (fun b:SpinSaddleCylinders I D=>b.2.1) (Sum.inl.inj eq)
        change |t.1|≤d
        rw [←time]
        exact abs_le.mpr u.2
      · cases eq
    · intro bd;exact ⟨Sum.inl (z,⟨t.1,abs_le.mp bd⟩),rfl⟩
  · constructor
    · rintro ⟨(a|b),eq⟩
      · cases eq
      · have h:b.1=z.1:=congrArg Subtype.val (Sum.inr.inj eq)
        change |k.height s z.1|≤d
        rw [←h]
        exact ((spinMorsePlane_crop k ss dp dD _).mp b.2).2
    · intro bd
      exact ⟨Sum.inr ⟨z.1,(spinMorsePlane_crop k ss dp dD _).mpr ⟨z.2,bd⟩⟩,rfl⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinMorseModelInclude_range
