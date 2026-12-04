import TwoAxisHelicoid.PaperSpinDecodePoleSection

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Bundle
open scoped Topology ContDiff Manifold

variable {Y I : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
variable {E : Y → Type*} [∀ x,TopologicalSpace (E x)] [∀ x,AddCommGroup (E x)] [∀ x,Module ℂ (E x)]
  [TopologicalSpace (TotalSpace ℂ E)] [FiberBundle ℂ E]
variable {p : Y} (B : OriginalSpinPoleCharts E p I)

def OriginalSpinPoleCharts.encode (n : ℕ) (s : ∀ x,E x) (g : ℂ→ℂ) (i : I) (z : ℂ) : ℂ := by
  classical
  let x := (B.chart i).symm z
  exact if i=B.mark ∧ z=0 then g 0 else B.power n i z*B.scalar i x (s x)

theorem OriginalSpinPoleCharts.encoded_away (n : ℕ) (s : ∀ x,E x) (g : ℂ→ℂ) (i : I)
    (x : Y) (hx : x∈(B.chart i).source) (away : x≠p) :
    B.encode n s g i (B.chart i x)=B.power n i (B.chart i x)*B.scalar i x (s x) := by
  classical
  have no : ¬(i=B.mark ∧ B.chart i x=0) := by
    rintro ⟨rfl,h⟩
    exact away ((B.chart B.mark).injOn hx B.center (h.trans B.origin.symm))
  have val := congrArg (fun y=>B.scalar i y (s y)) ((B.chart i).left_inv hx)
  simp only [OriginalSpinPoleCharts.encode,ite_eq_right no,val]

theorem OriginalSpinPoleCharts.encode_center_germ (n : ℕ) (s : ∀ x,E x) (g : ℂ→ℂ)
    (germ : ∀ᶠ z in 𝓝[≠] (0:ℂ),s ((B.chart B.mark).symm z)=(g z/z^n) • B.frame B.mark ((B.chart B.mark).symm z)) :
    B.encode n s g B.mark =ᶠ[𝓝 (0:ℂ)] g := by
  classical
  filter_upwards [eventually_nhdsWithin_iff.mp germ] with z hz
  by_cases zero : z=0
  · simp [OriginalSpinPoleCharts.encode,zero]
  · simp only [OriginalSpinPoleCharts.encode,zero,and_false,ite_false,OriginalSpinPoleCharts.power,ite_true]
    rw [hz zero,map_smul,B.frame_read,smul_eq_mul,mul_one]
    field_simp [pow_ne_zero n zero]

/-- Original meromorphic sections have holomorphic numerator coefficients on
the whole marked chart and satisfy every overlap identity with the other
charts. This uses only their original smooth-section definition away from the
marked point and their prescribed Laurent germ there. -/
theorem OriginalSpinPoleCharts.encode_section [VectorBundle ℂ ℂ E] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
    (n : ℕ) (s : ∀ x,E x) (g : ℂ→ℂ)
    (regular : ∀ x,x≠p → ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω (fun y=>(⟨y,s y⟩ : TotalSpace ℂ E)) x)
    (hg : AnalyticAt ℂ g 0)
    (germ : ∀ᶠ z in 𝓝[≠] (0:ℂ),s ((B.chart B.mark).symm z)=(g z/z^n) • B.frame B.mark ((B.chart B.mark).symm z)) :
    (B.singleFiberSystem n).Coefficients () (B.encode n s g) := by
  classical
  constructor
  · intro i z hz
    change z∈(B.chart i).target at hz
    by_cases bad : (B.chart i).symm z=p
    · have center : p∈(B.chart i).source := Eq.mp (congrArg (fun y=>y∈(B.chart i).source) bad) ((B.chart i).map_target hz)
      have mark : i=B.mark := by_contra fun no=>B.avoid i no center
      subst i
      have orig := ((B.chart B.mark).right_inv hz).symm.trans ((congrArg (B.chart B.mark) bad).trans B.origin)
      subst z
      exact hg.congr (B.encode_center_germ n s g germ).symm
    · have raw := (B.power_holomorphic n i z).mul (B.read_analytic i s z hz (regular _ bad))
      apply raw.congr
      by_cases mark : i=B.mark
      · subst i
        have neq : z≠0 := by
          intro eq
          have cen := (B.chart B.mark).left_inv B.center
          rw [B.origin] at cen
          exact bad (eq ▸ cen)
        filter_upwards [eventually_ne_nhds neq] with w nw
        simp [OriginalSpinPoleCharts.encode,nw]
      · exact Eventually.of_forall fun w=>by simp [OriginalSpinPoleCharts.encode,mark]
  · intro i j z hz
    change z∈B.overlap i j at hz
    have it := hz.1
    have ix := (B.chart i).map_target it
    let x := (B.chart i).symm z
    have co : B.chart i x=z := (B.chart i).right_inv it
    have jx : x∈(B.chart j).source := hz.2
    change B.encode n s g i z=B.multiplier n i j z*B.encode n s g j (B.change i j z)
    by_cases same : i=j
    · subst j
      simp only [OriginalSpinPoleCharts.multiplier,ite_true,one_mul,OriginalSpinPoleCharts.change,(B.chart i).right_inv it]
    · have away : x≠p := by
        intro eq
        have im : i=B.mark := by
          by_contra no
          apply B.avoid i no
          exact Eq.mp (congrArg (fun y=>y∈(B.chart i).source) eq) ix
        have jm : j=B.mark := by
          by_contra no
          apply B.avoid j no
          exact Eq.mp (congrArg (fun y=>y∈(B.chart j).source) eq) jx
        exact same (im.trans jm.symm)
      change B.encode n s g i z=B.multiplier n i j z*B.encode n s g j (B.chart j x)
      have left := B.encoded_away n s g i x ix away
      have scaled := B.scaled_change n i j x ix jx away (s x)
      rw [co] at left scaled
      rw [left,B.encoded_away n s g j x jx away]
      exact scaled

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.OriginalSpinPoleCharts.encode_center_germ
#print axioms TwoAxisHelicoid.Paper.OriginalSpinPoleCharts.encode_section

