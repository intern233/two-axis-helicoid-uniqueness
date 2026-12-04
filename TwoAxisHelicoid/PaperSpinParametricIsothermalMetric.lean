import TwoAxisHelicoid.PaperSpinGeneralParametricBeltrami
import TwoAxisHelicoid.Vendor.Plateau.Analysis.Complex.Beltrami.Conformality
import TwoAxisHelicoid.Vendor.Plateau.Analysis.Complex.Beltrami.AnalyticCoordinates

noncomputable section
namespace TwoAxisHelicoid.Paper
open DifferentialGeometry.Analysis Set Filter Topology
open scoped ContDiff ComplexConjugate

theorem spinWirtingerLinear_parts (u v : ℂ) :
    complexLinearPart (spinWirtingerLinear u v) = u ∧ complexAntilinearPart (spinWirtingerLinear u v) = v := by
  simp [complexLinearPart,complexAntilinearPart,spinWirtingerLinear_apply]
  constructor <;> ring_nf <;> rw [Complex.I_sq] <;> ring

def spinPlaneMetricCoefficient (a b c : ℝ × ℂ → ℝ) (x : ℝ × ℂ) : ℂ :=
  beltramiCoefficient (a x) (b x) (c x)

theorem spinWirtingerLinear_metricGram {a b c : ℝ} (ha : 0<a) (hdet : 0<a*b-c^2) {D : ℂ} (hD : D≠0) :
    let L := spinWirtingerLinear D (beltramiCoefficient a b c * D)
    ∃ lam : ℝ, 0<lam ∧ Complex.normSq (L 1)=lam*a ∧ Complex.normSq (L Complex.I)=lam*b ∧
      (conj (L 1)*L Complex.I).re=lam*c ∧ 0<(conj (L 1)*L Complex.I).im := by
  intro L
  have hh := spinWirtingerLinear_parts D (beltramiCoefficient a b c * D)
  have hL : L ≠ 0 := by
    intro he
    apply hD
    rw [←hh.1]
    change complexLinearPart L = 0
    simp [he,complexLinearPart]
  apply (beltrami_eq_iff_positive_conformal_gram ha hdet L hL).mp
  exact hh.2.trans (congrArg (beltramiCoefficient a b c * ·) hh.1.symm)

theorem spinMetricFamily_isothermalCoordinates {a b c : ℝ × ℂ → ℝ} {S : Set (ℝ × ℂ)} {p : ℝ}
    (hS : IsOpen S) (hp : (p,(0:ℂ))∈S) (ha : ContDiffOn ℝ ∞ a S) (hb : ContDiffOn ℝ ∞ b S) (hc : ContDiffOn ℝ ∞ c S)
    (hpos : ∀ x∈S, 0<a x) (hdet : ∀ x∈S, 0<a x*b x-(c x)^2) :
    ∃ C : SpinLocalBeltramiFamily (spinPlaneMetricCoefficient a b c) p,
      ∀ (t : C.time) (z : ℂ), z∈C.disk →
        let L := fderiv ℝ (C.chart t) z
        ∃ lam : ℝ, 0<lam ∧ Complex.normSq (L 1)=lam*a (t.1,z) ∧ Complex.normSq (L Complex.I)=lam*b (t.1,z) ∧
          (conj (L 1)*L Complex.I).re=lam*c (t.1,z) ∧ 0<(conj (L 1)*L Complex.I).im := by
  obtain ⟨C⟩ := spinLocalBeltramiFamily_of_arbitrary_smooth_germ hS hp
    (contDiffOn_beltramiCoefficient ha hb hc hpos hdet) (norm_beltramiCoefficient_lt_one (hpos _ hp) (hdet _ hp))
  obtain ⟨T,V,hT,ht,hV,hv,hsub⟩ := mem_nhds_prod_iff'.mp (hS.mem_nhds hp)
  let C' : SpinLocalBeltramiFamily (spinPlaneMetricCoefficient a b c) p :=
    C.restrictOfEq T hT ht V hV hv (fun _ _ _ _=>rfl)
  refine ⟨C',?_⟩
  intro t z hz
  have hx : (t.1,z)∈S := hsub ⟨t.2.2,hz.2⟩
  dsimp only
  rw [(C'.beltrami t z hz).fderiv]
  exact spinWirtingerLinear_metricGram (hpos _ hx) (hdet _ hx) (C'.dz_ne t z)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinMetricFamily_isothermalCoordinates
