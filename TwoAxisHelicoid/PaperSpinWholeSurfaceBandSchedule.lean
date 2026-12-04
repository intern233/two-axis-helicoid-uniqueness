import TwoAxisHelicoid.PaperSpinMorsePlaneBandTypes
import TwoAxisHelicoid.PaperSpinFiniteCriticalHeightCuts

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Filter Topology Function Bundle Manifold
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)

variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]

structure SpinMorseBandSchedule (Y:Type) [TopologicalSpace Y] [ChartedSpace ℂ Y] where
  morse : SpinCompactSurfaceMorseFunction Y
  walls : Finset ℝ
  lower : ℝ
  upper : ℝ
  ordered : lower<upper
  bounds : ∀b∈walls,b∈Icc lower upper
  endpoints : lower∈walls ∧ upper∈walls
  span : ∀q:Y,morse.height q∈Ioo lower upper
  regular : ∀b∈walls,∀q:Y,morse.height q=b → spinSurfaceRegularAt morse.height q
  band : ∀x∈walls,∀y∈walls,x<y → (∀b∈walls,b∉Ioo x y) →
    ∃ ε:ℝ,0<ε ∧ Nonempty (SpinMorseBandPicture morse.height ((x+y)/2) ((y-x)/2+ε))

variable [T2Space Y] [CompactSpace Y] [ConnectedSpace Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E:Y→Type*) [∀b,TopologicalSpace (E b)] [∀b,AddCommGroup (E b)] [∀b,Module ℂ (E b)] [∀b,Module ℝ (E b)]
  [∀b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E Rp] (μ:Bundle.TotalSpace ℂ E→SurfaceCotangentTotal (Y:=Y)) (sq:IsSurfaceSpinSquare E μ)

include E μ sq in
theorem spin_actual_whole_surface_band_schedule : Nonempty (SpinMorseBandSchedule Y) := by
  classical
  obtain ⟨M⟩:=spinCompactSurfaceMorseFunction_exists (Y:=Y)
  let J:=↥M.critical
  let v (i:J):=M.height i.1
  have inj:Injective v:=fun i j eq=>Subtype.ext (M.distinct i.2 j.2 eq)
  obtain ⟨η,ep,_,_,sepη⟩:=spinFiniteMorseUniformRadius v (fun _=>1) inj (fun _=>zero_lt_one)
  have localBand (i:J):∃r:ℝ,0<r ∧ ∀d:ℝ,0<d → d≤r → Nonempty (SpinMorseBandPicture M.height (v i) d):=by
    obtain ⟨s,t,R,c,ss,tt,rp,pc,cz,disk,model⟩:=M.normal i.1 i.2
    apply spinMorseBandPicture_critical E μ sq M.smooth ep rp c pc cz disk ss tt model
    intro y hy ne
    by_contra bad
    let j:J:=⟨y,(M.critical_iff y).mpr bad⟩
    have diff:j≠i:=fun eq=>ne (congrArg Subtype.val eq)
    have sep:=sepη j i diff
    have b:|v j-v i|≤η:=abs_le.mpr ⟨by change -η≤M.height y-v i;linarith [hy.1],by change M.height y-v i≤η;linarith [hy.2]⟩
    linarith
  choose r hr localBuild using localBand
  obtain ⟨δ,δp,ds,sm,sep⟩:=spinFiniteMorseUniformRadius v r inj hr
  have compact:=isCompact_range M.smooth.continuous
  obtain ⟨l,lb⟩:=compact.bddBelow
  obtain ⟨u,ub⟩:=compact.bddAbove
  have bound (y:Y):l≤M.height y ∧ M.height y≤u:=⟨lb (mem_range_self y),ub (mem_range_self y)⟩
  let low:=l-2
  let high:=u+2
  let W:=spinMorseHeightWalls v δ low high
  have lowb (i:J):low≤v i-δ:=by dsimp [low,v];linarith [(bound i.1).1]
  have highb (i:J):v i+δ≤high:=by dsimp [high,v];linarith [(bound i.1).2]
  have non:Nonempty Y:=inferInstance
  have hlh:low<high:=by dsimp [low,high];linarith [(bound non.some).1,(bound non.some).2]
  refine ⟨M,W,low,high,hlh,?_,?_,?_,?_,?_⟩
  · intro z zw
    rcases (spinMorseHeightWalls_iff ..).mp zw with rfl|rfl|⟨i,rfl⟩|⟨i,rfl⟩
    · exact ⟨le_rfl,hlh.le⟩
    · exact ⟨hlh.le,le_rfl⟩
    · exact ⟨lowb _,by linarith [highb i]⟩
    · exact ⟨by linarith [lowb i],highb _⟩
  · exact ⟨(spinMorseHeightWalls_iff ..).mpr (Or.inl rfl),(spinMorseHeightWalls_iff ..).mpr (Or.inr (Or.inl rfl))⟩
  · intro y
    exact ⟨by dsimp [low];linarith [(bound y).1],by dsimp [high];linarith [(bound y).2]⟩
  · intro b wb y eq
    by_contra bad
    let i:J:=⟨y,(M.critical_iff y).mpr bad⟩
    have vb:v i=b:=eq
    rcases spinMorseWall_outside_critical δp lowb highb sep wb i with o|o <;> linarith
  · intro x wx y wy xy adj
    rcases spinMorseAdjacent_walls δp lowb highb sep wx wy adj with ⟨i,ex,ey⟩|away
    · refine ⟨δ,δp,?_⟩
      rw [ex,ey,show (v i-δ+(v i+δ))/2=v i by ring,show (v i+δ-(v i-δ))/2+δ=2*δ by ring]
      exact localBuild i _ (by positivity) (by linarith [sm i])
    · obtain ⟨ε,εp,separate⟩:=spinMorseRegularGap_enlarge v away
      refine ⟨ε,εp,spinMorseBandPicture_regular E μ sq M.smooth (by linarith) ?_⟩
      intro z hz
      change |M.height z-(x+y)/2|≤(y-x)/2+ε at hz
      have bh:=abs_le.mp hz
      by_contra bad
      let i:J:=⟨z,(M.critical_iff z).mpr bad⟩
      apply separate i
      change x-ε≤M.height z ∧ M.height z≤y+ε
      exact ⟨by linarith [bh.1],by linarith [bh.2]⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_actual_whole_surface_band_schedule
