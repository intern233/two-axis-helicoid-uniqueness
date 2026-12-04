import TwoAxisHelicoid.PaperOriginalChartJetRange

set_option linter.style.haveILetI false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Bundle Function
open scoped Topology ContDiff Manifold

variable {Y I : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
variable {E : Y → Type*} [∀ x,TopologicalSpace (E x)] [∀ x,AddCommGroup (E x)] [∀ x,Module ℂ (E x)]
  [TopologicalSpace (TotalSpace ℂ E)]
variable {p : Y}

/-- A decoded zero original section has zero coefficients on every chart,
including the filled-in center of the numerator chart. -/
theorem OriginalSpinPoleCharts.zero_coefficients [FiberBundle ℂ E] (B : OriginalSpinPoleCharts E p I)
    (n : ℕ) (f : I→ℂ→ℂ) (hf : (B.singleFiberSystem n).Coefficients () f)
    (zero : ∀ x,B.decode n f x=0) : ∀ i,∀ z∈(B.chart i).target,f i z=0 := by
  have off (i : I) (z : ℂ) (hz : z∈(B.chart i).target) (away : (B.chart i).symm z≠p) : f i z=0 := by
    let x := (B.chart i).symm z
    have hx := (B.chart i).map_target hz
    have co : B.chart i x=z := (B.chart i).right_inv hz
    have eq := B.decode_at n f hf i x hx away
    have val := congrArg (B.scalar i x) ((zero x).symm.trans eq)
    rw [map_zero,map_smul,B.frame_read,smul_eq_mul,mul_one] at val
    have nz := B.power_nz n i x hx away
    have h := (div_eq_zero_iff.mp val.symm).resolve_right nz
    rwa [co] at h
  intro i z hz
  by_cases away : (B.chart i).symm z≠p
  · exact off i z hz away
  · have center := not_ne_iff.mp away
    have hc := (hf.1 i z hz).continuousAt
    apply tendsto_nhds_unique_of_eventuallyEq hc.continuousWithinAt (tendsto_const_nhds : Tendsto (fun _ : ℂ=>(0:ℂ)) (𝓝[≠] z) (𝓝 0))
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((B.chart i).open_target.mem_nhds hz),self_mem_nhdsWithin] with w hw different
    apply off i w hw
    intro eq
    exact different ((B.chart i).symm.injOn hw hz (eq.trans center.symm))

variable [IsManifold 𝓘(ℂ) ω Y]
variable (E) (μ : TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)) (A : SpinHolomorphicAtlas E μ) (p)

/-- Fiberwise separation required in the moving-chart compactness theorem
is exactly injectivity of the original Laurent-jet evaluation. -/
theorem originalSpinCurve_chart_jet_separates [T1Space Y] :
    letI := A.fb
    ∀ (B : OriginalSpinPoleCharts E p I) (n : ℕ),
    (B.singleFiberSystem n).JetSeparates B.mark (n+n) () ↔
    Injective (boundedSpinPoleJetLinear E μ A p (B.chart B.mark) (B.frame B.mark) n
      (Eventually.of_forall fun z=>B.frame_nonzero E p B.mark ((B.chart B.mark).symm z))) := by
  letI := A.fb
  letI := A.vb
  letI := A.ha
  intro B n
  let d := B.chart B.mark
  let u := B.frame B.mark
  let D := boundedPoleSpinSections E μ A p d u n
  let J := boundedSpinPoleJetLinear E μ A p d u n (Eventually.of_forall fun z=>B.frame_nonzero E p B.mark (d.symm z))
  let N := boundedSpinNumerator E μ A p d u n
  obtain ⟨decode,encode⟩ := originalSpinCurve_chart_numerators E μ A p B n
  constructor
  · intro sep
    have zero (s : D) (h : J s=0) : s=0 := by
      obtain ⟨f,hf,germ,point⟩ := encode s
      have all := (splitLaurentJet_eq_zero_iff n (spinTaylorCoefficient (N s))).mp h
      have van := sep f hf fun m=>by
        rw [←spinTaylorCoefficient_eq_of_germ germ]
        exact all m.val m.isLt
      apply Subtype.ext
      funext x
      by_cases eq : x=p
      · subst x
        exact ((boundedPoleSpinSections_mem E μ A p d u n s).mp s.property).1
      · obtain ⟨i,ix⟩ := B.cover x
        have atPoint := point i x ix eq
        rw [van i (B.chart i x) ((B.chart i).map_source ix)] at atPoint
        have sc := (mul_eq_zero.mp atPoint.symm).resolve_left (B.power_nz n i x ix eq)
        exact (B.scalar i x).injective (sc.trans (map_zero _).symm)
    intro s t eq
    exact sub_eq_zero.mp (zero (s-t) (by rw [map_sub]; exact sub_eq_zero.mpr eq))
  · intro inj f hf all
    obtain ⟨s,value,germ⟩ := decode f hf
    have hj : J s=0 := (splitLaurentJet_eq_zero_iff n (spinTaylorCoefficient (N s))).mpr fun k hk=>by
      rw [spinTaylorCoefficient_eq_of_germ germ]
      exact all ⟨k,hk⟩
    have zs : s=0 := inj (hj.trans (map_zero J).symm)
    apply B.zero_coefficients n f hf
    intro x
    have raw := congrFun value x
    rw [zs] at raw
    exact raw.symm

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.OriginalSpinPoleCharts.zero_coefficients
#print axioms TwoAxisHelicoid.Paper.originalSpinCurve_chart_jet_separates

